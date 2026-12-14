import KMSTRAM.Generated

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {α : Type} {e : ι → α → Data} {l : ι → List α}
  {P Q : ι → Prop} {a b : ι → Edge} {es : ι → List Edge}

theorem Decides.imp (p : Decides src x P) (q : Decides src x Q) :
    Decides src x (fun j => P j → Q j) :=
  (p.neg.or q).congr (by intro j;grind)

theorem Decides.dany (list : Fast src x (fun j => row (e j) (l j)))
    (s : Space src x) (pred : ι → α → Prop)
    (test : Decides (fun m : Slots l => src m.1)
      (fun m => .pair (x m.1) (e m.1 (item l m))) (fun m => pred m.1 (item l m))) :
    Decides src x (fun j => ∃ a ∈ l j, pred j a) := by
  classical
  let f (j : ι) (a : α) := decide (pred j a)
  have someRun := list.dfind (list.dlen s) f (test.congr (by simp [f]))
  exact someRun.dsome.congr (by simp [List.find?_isSome,f])

theorem Decides.dall (list : Fast src x (fun j => row (e j) (l j)))
    (s : Space src x) (pred : ι → α → Prop)
    (test : Decides (fun m : Slots l => src m.1)
      (fun m => .pair (x m.1) (e m.1 (item l m))) (fun m => pred m.1 (item l m))) :
    Decides src x (fun j => ∀ a ∈ l j, pred j a) :=
  (dany list s (fun j a => ¬pred j a) test.neg).neg.congr (by simp)

theorem Fast.dfilter (list : Fast src x (fun j => row (e j) (l j)))
    (s : Space src x) (pred : ι → α → Bool)
    (test : Decides (fun m : Slots l => src m.1)
      (fun m => .pair (x m.1) (e m.1 (item l m))) (fun m => pred m.1 (item l m))) :
    Fast src x (fun j => row (e j) ((l j).filter (pred j))) := by
  have len := list.dlen s
  refine list.dsuffix len (fun j us => row (e j) (us.filter (pred j)))
    (Fast.fixed _ _ (.pair (.atom 0) (.atom 0))) ?_
  have arg := Fast.id (fun m : Slots l => src m.1) (fun m => .pair (x m.1)
    (.pair (row (e m.1) (item l m :: after l m)) (row (e m.1) ((after l m).filter (pred m.1)))))
  have head := arg.snd.fst.duncons.fst
  have pass := test.comp (arg.fst.pair head)
  have append := Fast.dcons (a := item l) (e := fun m : Slots l => e m.1) head arg.snd.snd
    (len.after.mono (fun _ => List.length_filter_le _ _))
  refine (pass.branch append arg.snd.snd).congr ?_
  intro m
  simp only [List.filter_cons]
  split <;> rfl

theorem Decides.edgeEq (h : Fast src x (fun j => edge (a j)))
    (g : Fast src x (fun j => edge (b j))) (s : Space src x) :
    Decides src x (fun j => a j = b j) := by
  have same := Decides.priceEq (h.snd.snd.price s) (g.snd.snd.price s)
  refine ((Decides.eq h.fst g.fst).and ((Decides.eq h.snd.fst g.snd.fst).and same)).congr ?_
  intro j
  cases a j
  cases b j
  simp

theorem Decides.memEdge (aRun : Fast src x (fun j => edge (a j)))
    (l : Fast src x (fun j => row edge (es j))) (s : Space src x) :
    Decides src x (fun j => a j ∈ es j) := by
  let ix (m : Slots es) := m.1
  have arg := Fast.id (fun m : Slots es => src m.1) (fun m => .pair (x m.1) (edge (item es m)))
  have eq := Decides.edgeEq (arg.fst.comp (aRun.pull ix)) arg.snd (l.slots s)
  exact (Decides.any l (l.len s) (fun j u => a j = u) eq).congr (by simp)

end KMST.RAM
