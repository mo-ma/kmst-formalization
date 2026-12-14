import KMSTRAM.PriceTests

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {α β : Type} {e : ι → α → Data} {xs ys : ι → List α} {v : ι → Option α}

theorem Fast.djoin (l : Fast src x (fun j => row (e j) (xs j)))
    (r : Fast src x (fun j => row (e j) (ys j)))
    (a : Bound src (fun j => (xs j).length)) (b : Bound src (fun j => (ys j).length)) :
    Fast src x (fun j => row (e j) (xs j ++ ys j)) := by
  have join := l.asData.append (a.mono (by simp)) r.asData (b.mono (by simp))
  exact join.congr (by intro j;rw [← List.map_append,row_map];rfl)

theorem Fast.dflatMap (l : Fast src x (fun j => row (e j) (xs j)))
    (s : Space src x) (d : ι → β → Data) (f : ι → α → List β)
    (step : Fast (fun m : Slots xs => src m.1)
      (fun m => .pair (x m.1) (e m.1 (item xs m))) (fun m => row (d m.1) (f m.1 (item xs m)))) :
    Fast src x (fun j => row (d j) ((xs j).flatMap (f j))) := by
  have len := l.dlen s
  have cap := step.dlen (l.dslots s)
  have size := (len.flat f cap).pull (fun m : Slots xs => m.1)
  refine l.dsuffix len (fun j us => row (d j) (us.flatMap (f j)))
    (Fast.fixed _ _ (.pair (.atom 0) (.atom 0))) ?_
  have arg := Fast.id (fun m : Slots xs => src m.1) (fun m => .pair (x m.1)
    (.pair (row (e m.1) (item xs m :: after xs m)) (row (d m.1) ((after xs m).flatMap (f m.1)))))
  have nxt := (arg.fst.pair arg.snd.fst.duncons.fst).comp step
  refine (nxt.djoin arg.snd.snd cap (size.mono ?_)).congr (by simp)
  intro m
  have eq := congrArg (fun zs => (List.flatMap (f m.1) zs).length)
    (List.take_append_drop (m.2.val+1) (xs m.1))
  simp only [List.flatMap_append,List.length_append] at eq
  unfold after
  omega

theorem Fast.dfind (l : Fast src x (fun j => row (e j) (xs j)))
    (len : Bound src (fun j => (xs j).length)) (q : ι → α → Bool)
    (test : Decides (fun m : Slots xs => src m.1)
      (fun m => .pair (x m.1) (e m.1 (item xs m))) (fun m => q m.1 (item xs m))) :
    Fast src x (fun j => optional (e j) ((xs j).find? (q j))) := by
  refine l.dsuffix len (fun j us => optional (e j) (us.find? (q j)))
    (Fast.fixed _ _ (.pair (.atom 0) (.atom 0))) ?_
  have arg := Fast.id (fun m : Slots xs => src m.1) (fun m => .pair (x m.1)
    (.pair (row (e m.1) (item xs m :: after xs m)) (optional (e m.1) ((after xs m).find? (q m.1)))))
  have head := arg.snd.fst.duncons.fst
  have pass := test.comp (arg.fst.pair head)
  refine (pass.branch ((Fast.const _ _ 1).pair head) arg.snd.snd).congr ?_
  intro m
  dsimp only
  rw [List.find?_cons]
  cases q m.1 (item xs m) <;> rfl

theorem Fast.doption (h : Fast src x (fun j => optional (e j) (v j))) :
    Fast src x (fun j => optional _root_.id ((v j).map (e j))) :=
  h.congr (by intro j;cases v j <;> rfl)

theorem Fast.dsome (h : Fast src x (fun j => optional (e j) (v j))) :
    Decides src x (fun j => (v j).isSome) := h.doption.isSome.congr (by simp)

theorem Fast.dget (h : Fast src x (fun j => optional (e j) (v j))) (hv : ∀ j, (v j).isSome) :
    Fast src x (fun j => e j ((v j).get (hv j))) :=
  (h.doption.get (by simpa using hv)).congr (by simp)

end KMST.RAM
