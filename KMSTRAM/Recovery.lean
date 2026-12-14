import KMSTRAM.LegRun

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
variable {as : ι → List Test.Leg} {a₁ : ι → Test.Leg} {e : ι → Edge} {z : ι → Test.Recovery}

noncomputable def recoveryData (r : Test.Recovery) :=
  Data.pair (row Data.atom r.charged) (.pair (row edge r.edges) (flag r.cut))

theorem Fast.legPool (list : Fast src x (fun j => row legData (as j))) (s : Space src x) :
    Fast src x (fun j => row edge (Test.pool (as j))) :=
  list.dflatMap s (fun _ => edge) (fun _ => Test.Leg.edges) (by exact (Fast.id _ _).snd.snd.snd)

theorem Fast.legItems (list : Fast src x (fun j => row legData (as j))) (s : Space src x) :
    Fast src x (fun j => row Data.atom (Test.items (as j))) :=
  list.dflatMap s (fun _ => Data.atom) (fun _ => Test.Leg.labels) (by exact (Fast.id _ _).snd.snd.fst)

theorem Decides.used (data : Fast src x (fun j => legData (a₁ j)))
    (seen : Fast src x (fun j => row Data.atom (us j))) (s : Space src x) :
    Decides src x (fun j => (a₁ j).labels.any (fun v => decide (v ∈ us j))) := by
  let ls j := (a₁ j).labels
  let ix (m : Slots ls) := m.1
  have arg := Fast.id (fun m : Slots ls => src m.1) (fun m => .pair (x m.1) (.atom (item ls m)))
  have test := Decides.mem arg.snd (arg.fst.comp (seen.pull ix)) ((seen.len s).pull ix)
  exact (Decides.dany data.snd.fst s (fun j v => v ∈ us j) test).congr (by simp)

theorem recover_size (as : List Test.Leg) (seen : List Nat) :
    (Test.recover seen as).charged.length ≤ (Test.items as).length ∧
    (Test.recover seen as).edges.length ≤ (Test.pool as).length := by
  induction as with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons a as ih =>
    simp only [Test.pool,Test.items,List.flatMap_cons,List.length_append] at *
    rw [Test.recover]
    split
    · omega
    · split <;> simp only [List.length_append] <;> omega

theorem flat_suffix {α β : Type} (xs : ι → List α) (m : Slots xs) (f : α → List β) :
    ((after xs m).flatMap f).length ≤ ((xs m.1).flatMap f).length := by
  unfold after
  conv => rhs;rw [← List.take_append_drop (m.2.val+1) (xs m.1), List.flatMap_append,List.length_append]
  exact Nat.le_add_left _ _

theorem Fast.recover (list : Fast src x (fun j => row legData (as j)))
    (seen : Fast src x (fun j => row Data.atom (us j))) (s : Space src x) :
    Fast src x (fun j => recoveryData (Test.recover (us j) (as j))) := by
  let ix (m : Slots as) := m.1
  let old (m : Slots as) := Test.recover (us m.1) (after as m)
  let inp (m : Slots as) := Data.pair (x m.1) (legData (item as m))
  let env (m : Slots as) := Data.pair (x m.1)
    (.pair (row legData (item as m :: after as m)) (recoveryData (old m)))
  have arg := Fast.id (fun m : Slots as => src m.1) env
  have base := Fast.id (fun m : Slots as => src m.1) inp
  have room := list.slots s
  have used := Decides.used base.snd (base.fst.comp (seen.pull ix)) room
  have cap := (list.legItems s).len s
  have count := (list.legPool s).len s
  have l : Bound (fun m : Slots as => src m.1) (fun m => (old m).charged.length) :=
    (cap.pull ix).mono (fun m => Nat.le_trans (recover_size _ _).1 (flat_suffix as m Test.Leg.labels))
  have r : Bound (fun m : Slots as => src m.1) (fun m => (old m).edges.length) :=
    (count.pull ix).mono (fun m => Nat.le_trans (recover_size _ _).2 (flat_suffix as m Test.Leg.edges))
  have hd := arg.snd.fst.uncons.fst
  have tl := arg.snd.snd
  have cut : Decides (fun m : Slots as => src m.1) env (fun m => (old m).cut) := tl.snd.snd
  have ids := hd.snd.fst.append (base.snd.snd.fst.len room) tl.fst l
  have edges := hd.snd.snd.append (base.snd.snd.snd.len room) tl.snd.fst r
  have stop := tl.fst.pair (edges.pair (Fast.fixed _ _ (flag (true = true))))
  have keep := ids.pair (edges.pair (Fast.fixed _ _ (flag (false = true))))
  refine list.suffix (list.len s) (fun j l => recoveryData (Test.recover (us j) l))
    (Fast.fixed _ _ (recoveryData ⟨[],[],false⟩)) ?_
  refine (cut.branch tl ((used.comp (arg.fst.pair hd)).branch stop keep)).congr ?_
  intro m
  simp only [Test.recover,old,recoveryData]
  split <;> first | rfl | split <;> simp [flag]

end KMST.RAM
