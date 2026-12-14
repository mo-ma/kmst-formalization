import KMSTRAM.DirectRun

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {G H : ι → Graph} {M : Nat} {us vs : ι → List Nat} {v r : ι → Nat}
  {a : ι → Tree} {es : ι → List Edge} {q : ι → KMST.Test.Scale}
  {E : ι → PrizeFlow.Set} {c : ι → PrizeFlow.Connection} {l : ι → PrizeFlow.Labels}

variable {b d : ι → Test.Block} {bs cs : ι → Test.Chain} {rs : ι → List Test.Chain}
  {w : ι → Nat}

def blockData (b : Test.Block) :=
  Data.pair (.atom b.src) (.pair (.atom b.dst) (row Data.atom b.ids))
def chainData := row blockData
def rawBlocks (q : Test.Scale) (G : Graph) :=
  (List.range G.n).flatMap fun v => (List.range G.n).flatMap fun w =>
    (Test.words (List.range G.n) (min G.n q.cap)).map (Test.Block.mk v w)

theorem raw_spec {a : Test.Block} {q : Test.Scale} {G : Graph} (h : a ∈ rawBlocks q G) :
    a.ids ⊆ List.range G.n ∧ a.ids.length ≤ q.cap := by
  obtain ⟨_,_,m⟩ := List.mem_flatMap.mp h
  obtain ⟨_,_,m⟩ := List.mem_flatMap.mp m
  obtain ⟨_,hw,rfl⟩ := List.mem_map.mp m
  have prop := Test.words_iff.mp hw
  exact ⟨prop.1,Nat.le_trans prop.2 (Nat.min_le_right _ _)⟩

theorem block_len {a : Test.Block} {q : Test.Scale} {G : Graph} (h : a ∈ Test.blocks q G) :
    a.ids.length ≤ q.cap :=
  (raw_spec (List.mem_filter.mp h).1).2

namespace ScaleRun
variable (h : ScaleRun src x G q M)
include h

theorem raw :
    Fast src x (fun j => row blockData (rawBlocks (q j) (G j))) := by
  let vs j := List.range (G j).n
  let ys (u : Slots vs) := vs u.1
  let ws (m : Slots ys) := Test.words (vs m.1.1) (min (G m.1.1).n (q m.1.1).cap)
  let part j v w := (Test.words (vs j) (min (G j).n (q j).cap)).map (Test.Block.mk v w)
  have sub := h.each h.vertices
  have low := sub.each sub.vertices
  refine h.vertices.dflatMap h.space (fun _ => blockData) (fun j v => (vs j).flatMap (part j v)) ?_
  refine sub.vertices.dflatMap sub.space (fun _ => blockData) (fun m => part m.1 (item vs m)) ?_
  have arg := Fast.id (fun u : Slots ws => src u.1.1.1) (fun u =>
    .pair (.pair (.pair (x u.1.1.1) (.atom (item vs u.1.1))) (.atom (item ys u.1)))
      (row Data.atom (item ws u)))
  exact low.choices.map (low.choices.len low.space) blockData
    (fun m => Test.Block.mk (item vs m.1) (item ys m)) (arg.fst.fst.snd.pair (arg.fst.snd.pair arg.snd))

theorem threshold : Fraction src x (fun j => Test.threshold (q j)) :=
  (Fraction.const _ _ Test.multiplier).mul (h.upper.price h.space)

theorem qualified (data : Fast src x (fun j => blockData (b j)))
    (valid : ∀ j, (b j).ids ⊆ List.range (G j).n) :
    Decides src x (fun j => (b j).qualified (q j)) := by
  have sm := h.sum data.snd.snd valid
  exact (Decides.nodup data.snd.snd h.space).and ((h.allowed data.snd.snd valid).and
    ((Decides.priceLE h.threshold sm).and
      (Decides.priceLE sm ((Fraction.const _ _ 2).mul h.threshold))))

theorem blocks : Fast src x (fun j => row blockData (Test.blocks (q j) (G j))) := by
  refine h.raw.dfilter h.space (fun j b => decide (b.qualified (q j))) ?_
  exact ((h.each h.raw).qualified (Fast.id _ _).snd
    (fun m => (raw_spec (item_mem _ m)).1)).congr (by simp)

theorem blockTree (data : Fast src x (fun j => blockData (b j)))
    (mem : ∀ j, b j ∈ Test.blocks (q j) (G j)) :
    Fast src x (fun j => tree ((b j).tree (G j))) := by
  have tail := data.snd.fst.cons data.snd.snd (data.snd.snd.len h.space)
  refine h.steiner data.fst (data.fst.cons tail (tail.len h.space)) (M := M+2) ?_
  exact fun j => Nat.add_le_add_right (Nat.le_trans (block_len (mem j)) (h.limit j)) 2

theorem blockPrice (data : Fast src x (fun j => blockData (b j)))
    (mem : ∀ j, b j ∈ Test.blocks (q j) (G j)) :
    Fraction src x (fun j => (b j).price (q j) (G j)) :=
  ((h.blockTree data mem).treeCost h.space).sub ((Fraction.const _ _ Test.reward).mul
    (h.sum data.snd.snd (fun j => (Test.blocks_spec (mem j)).2.2.1.sub)))

end ScaleRun
end KMST.RAM
