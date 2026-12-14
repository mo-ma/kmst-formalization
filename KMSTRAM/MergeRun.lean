import KMSTRAM.Bank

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

structure UnionRun (src : ι → List Nat) (x : ι → Data) (i : ι → Input)
    (s : ι → Cash) (E : ι → PrizeFlow.Set) : Prop extends Bank src x i s where
  ends : Fast src x (fun j => groupData (E j))
  ok : ∀ j, (E j).valid (i j)

namespace UnionRun
variable (h : UnionRun src x i s E)
include h

theorem change (ix : κ → ι) {arg : κ → Data}
    (prev : Fast (fun j => src (ix j)) arg (fun j => x (ix j))) (space : Space (fun j => src (ix j)) arg) :
    UnionRun (fun j => src (ix j)) arg (fun j => i (ix j)) (fun j => s (ix j)) (fun j => E (ix j)) :=
  ⟨h.reindex ix prev space,prev.comp (h.ends.pull ix),fun j => h.ok (ix j)⟩

theorem inside {α : Type} {l : ι → List α} {enc : ι → α → Data}
    (list : Fast src x (fun j => row (enc j) (l j))) :
    UnionRun (fun m : Slots l => src m.1) (fun m => .pair (x m.1) (enc m.1 (item l m)))
      (fun m => i m.1) (fun m => s m.1) (fun m => E m.1) :=
  h.change (fun m : Slots l => m.1) (Fast.id _ _).fst (list.dslots h.space)

theorem hit (key : Fast src x (fun j => .atom (v j))) (valid : ∀ j, v j ∈ (i j).vertices) :
    Decides src x (fun j => PrizeFlow.hit (s j) (E j) (v j)) := by
  let vs j := (E j).nodes
  let ix (m : Slots vs) := m.1
  have list := h.ends.groupNodes h.space
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have c := (h.slots list).color arg.snd (fun m => h.ok m.1 (item_mem vs m))
  have test := Decides.eq c (arg.fst.comp ((h.color key valid).pull ix))
  exact (Decides.dany list h.space (fun j w => (s j).color w = (s j).color (v j)) test).congr
    (fun _ => touches_iff.symm)

theorem reaches : Decides src x (fun j => PrizeFlow.reaches (i j) (s j) (E j)) :=
  h.hit h.node (fun j => List.mem_range.mpr (i j).validRoot)

theorem target : Fast src x (fun j => .atom (PrizeFlow.target (i j) (s j) (E j))) :=
  h.reaches.select Data.atom h.node (h.color h.ends.fst (fun j => h.ok j List.mem_cons_self))

theorem pool (bonus : Fraction src x d) :
    Fraction src x (fun j => PrizeFlow.pool (i j) (s j) (E j) (d j)) := by
  have sub := h.inside h.vertices
  have val := sub.funds (Fast.id _ _).snd (item_mem _)
  have test := sub.hit (Fast.id _ _).snd (item_mem _)
  exact (h.vertices.total h.space
    (fun j v => if PrizeFlow.hit (s j) (E j) v then (s j).funds v else 0)
    (test.select fraction val.run (b := fun _ => 0) (Fast.fixed _ _ _))).add bonus

theorem retained (bonus : Fraction src x d) :
    Fast src x (fun j => fraction (PrizeFlow.retained (i j) (s j) (E j) (d j))) :=
  h.reaches.select fraction (a := fun _ => 0) (Fast.fixed _ _ _) (h.pool bonus).run

theorem merge (bonus : Fraction src x d) :
    Fast src x (fun j => cash (i j).G.n (PrizeFlow.merge (i j) (s j) (E j) (d j))) := by
  let vs j := (i j).vertices
  let ix (m : Slots vs) := m.1
  let merged j := PrizeFlow.merge (i j) (s j) (E j) (d j)
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have sub := h.inside h.vertices
  have c := sub.color arg.snd (item_mem _)
  have val := sub.funds arg.snd (item_mem _)
  have test := sub.hit arg.snd (item_mem _)
  have tar := arg.fst.comp (h.target.pull ix)
  have balance := arg.fst.comp ((h.retained bonus).pull ix)
  have take := (Decides.eq arg.snd tar).select fraction balance (b := fun _ => 0) (Fast.fixed _ _ _)
  have len := h.vertices.len h.space
  exact (h.vertices.map len Data.atom (fun j => (merged j).color)
    (test.select Data.atom tar c)).pair (h.vertices.map len fraction (fun j => (merged j).funds)
      (test.select fraction take val.run))

theorem keep (list : Fast src x (fun j => row Data.atom (us j))) (valid : ∀ j, us j ⊆ (i j).vertices) :
    Fast src x (fun j => row Data.atom (PrizeFlow.keep (s j) (E j) (us j))) := by
  have chk := (h.inside list).hit (Fast.id _ _).snd (fun m => valid m.1 (item_mem us m))
  exact list.dfilter h.space (fun j v => !PrizeFlow.hit (s j) (E j) v)
    (chk.neg.congr (by simp))

theorem touched (list : Fast src x (fun j => row Data.atom (us j))) (valid : ∀ j, us j ⊆ (i j).vertices) :
    Fast src x (fun j => row Data.atom ((us j).filter (PrizeFlow.hit (s j) (E j)))) :=
  list.dfilter h.space (fun j => PrizeFlow.hit (s j) (E j))
    ((h.inside list).hit (Fast.id _ _).snd (fun m => valid m.1 (item_mem us m)))

end UnionRun
end KMST.RAM
