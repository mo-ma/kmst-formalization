import KMSTRAM.Execution

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth PrizeFlow Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {s u₁ : ι → Cash} {d : ι → Rat} {us vs : ι → List Nat} {v : ι → Nat}
  {E : ι → PrizeFlow.Set} {a : ι → Budget} {b : ι → Band} {bs : ι → List Band}
  {r : ι → Row} {rs : ι → List (Support.Weight Row)} {f : ι → PrizeFlow.Frame}
  {o : ι → Offer} {es : ι → List Edge} {e : ι → Edge}
  {z : ι → Alarm} {pop : ι → Population} {st : ι → PrizeFlow.State Population}

theorem Fast.star (ends : Fast src x (fun j => groupData (E j))) (room : Space src x) :
    Fast src x (fun j => row edge (PrizeFlow.star (E j))) := by
  let xs j := (E j).rest
  let ix (m : Slots xs) := m.1
  have arg := Fast.id (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (.atom (item xs m)))
  exact ends.snd.map (ends.snd.len room) edge (fun j u => ⟨(E j).seed,u,0,Rat.le_refl⟩)
    ((arg.fst.comp (ends.fst.pull ix)).pair (arg.snd.pair (Fast.fixed _ _ (fraction 0))))

theorem Fast.pile (data : Fast src x (fun j => popData (n j) (pop j))) (room : Space src x) :
    Fast src x (fun j => row edge (PrizeFlow.pile (pop j))) := by
  have list := data.snd.snd
  have links := list.dflatMap room (fun _ => edge) (fun _ o => PrizeFlow.star o.endpoints)
    (by exact (Fast.id _ _).snd.fst.star (list.slots room))
  exact data.snd.fst.dappend links room

def scanData (n : Nat) (p : Cash × List Edge) := Data.pair (RAM.labels n p.1.color) (row edge p.2)

theorem Problem.scanStep (h : Problem src x i)
    (data : Fast src x (fun j => edge (e j))) (valid : ∀ j, (PrizeFlow.pair (e j)).valid (i j))
    (old : Fast src x (fun j => scanData (i j).G.n (PrizeFlow.scan (i j) (es j)))) :
    Fast src x (fun j => scanData (i j).G.n (PrizeFlow.scan (i j) (e j :: es j))) := by
  let bank (j : ι) : Cash := ⟨(PrizeFlow.scan (i j) (es j)).1.color,fun _ => 0⟩
  have zero := h.vertices.map (h.vertices.len h.space) fraction (fun _ _ => 0) (Fast.fixed _ _ _)
  have u : UnionRun src x i bank (fun j => PrizeFlow.pair (e j)) :=
    ⟨⟨h,old.fst.pair zero⟩,data.pairGroup,valid⟩
  have c := (u.merge (Fraction.const _ _ 0)).fst
  have left := u.color data.fst (fun j => valid j List.mem_cons_self)
  have right := u.color data.snd.fst (fun j => valid j (List.mem_cons_of_mem _ List.mem_cons_self))
  have next := (Decides.eq left right).select (row edge) old.snd (data.cons old.snd (old.snd.len h.space))
  exact c.pair next

theorem Problem.scanPile (h : Problem src x i) (list : Fast src x (fun j => row edge (es j)))
    (ok : ∀ j, PrizeFlow.Within (i j) (es j)) :
    Fast src x (fun j => scanData (i j).G.n (PrizeFlow.scan (i j) (es j))) := by
  let ix (m : Slots es) := m.1
  let tail (m : Slots es) := PrizeFlow.scan (i m.1) (after es m)
  let entry (m : Slots es) := scanData (i m.1).G.n (tail m)
  let env (m : Slots es) := Data.pair (.pair (x m.1) (edge (item es m))) (entry m)
  have arg := Fast.id (fun m : Slots es => src m.1) env
  have spec (m : Slots es) := scan_spec (i := i m.1) (es := after es m)
    (fun _ he => ok m.1 _ (after_sub es m he))
  have count : Bound (fun m : Slots es => src m.1) (fun m => (tail m).2.length) :=
    (h.order.pull ix).mono (fun m => Nat.le_trans (Nat.le_add_left _ _) (spec m).size)
  obtain ⟨_,cap,small⟩ := list.edgeRoom h.space
  have out := Foot.edges (cap.pull ix) count
    (fun m _ he => small _ _ (after_sub es m ((spec m).sub he)))
  have mem : Space (fun m : Slots es => src m.1) env :=
    (list.slots h.space).extend ((Foot.labels (h.order.pull ix) _).pair out)
  have sub := (h.pull ix).comp arg.fst.fst mem
  have go := sub.scanStep arg.fst.snd (fun m => ok m.1 _ (item_mem es m))
    (es := after es) arg.snd
  have start : Fast src x (fun j => RAM.labels (i j).G.n id) :=
    h.vertices.congr (by simp [RAM.labels,Input.vertices])
  have frame := Fast.id (fun m : Slots es => src m.1) (fun m => .pair (x m.1)
    (.pair (row edge (item es m :: after es m)) (entry m)))
  exact list.suffix (list.len h.space) (fun j xs => scanData (i j).G.n (PrizeFlow.scan (i j) xs))
    (start.pair (Fast.nil _ _ edge))
    (((frame.fst.pair frame.snd.fst.uncons.fst).pair frame.snd.snd).comp go)

end KMST.RAM
