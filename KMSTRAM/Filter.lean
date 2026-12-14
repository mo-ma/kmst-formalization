import KMSTRAM.Decisions

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

variable {ι α β : Type} {src : ι → List Nat} {x : ι → Data}
  {xs : ι → List α} {e : α → Data} {v : ι → Option α}

theorem Fast.optList (o : Fast src x (fun i => optional e (v i))) :
    Fast src x (fun i => row e (v i).toList) := by
  refine o.isSome.casesOn ?_ ?_
  · let ix (j : {i // (v i).isSome}) := j.val
    have val := (o.pull ix).get (fun j => j.property)
    have out := Fast.cons (a := fun j : {i // (v i).isSome} => (v j.val).get j.property)
      val (Fast.nil _ _ e) (Bound.const _ 0)
    refine out.congr ?_
    intro j
    exact congrArg (fun u => row e u.toList) (Option.some_get j.property)
  · refine (Fast.nil _ _ e).congr ?_
    intro j
    rw [Option.not_isSome_iff_eq_none.mp j.property];rfl

theorem map_option (l : List α) (f : α → Option β) :
    l.flatMap (fun a => (f a).toList) = l.filterMap f := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons,List.filterMap_cons,ih];cases f a <;> rfl

theorem Fast.filterMap (h : Fast src x (fun i => row e (xs i)))
    (cap : Bound src (fun i => (xs i).length)) (d : β → Data) (f : ι → α → Option β)
    (step : Fast (fun j : Slots xs => src j.1)
      (fun j => .pair (x j.1) (e (item xs j))) (fun j => optional d (f j.1 (item xs j)))) :
    Fast src x (fun i => row d ((xs i).filterMap (f i))) := by
  have run := h.flatMap cap d (fun i a => (f i a).toList)
    ((Bound.const _ 1).mono (by
      intro j
      dsimp only
      cases f j.1 (item xs j) <;> simp)) step.optList
  exact run.congr (by intro i;rw [map_option])

theorem Fast.filter (h : Fast src x (fun i => row e (xs i)))
    (cap : Bound src (fun i => (xs i).length)) (p : ι → α → Bool)
    (test : Decides (fun j : Slots xs => src j.1)
      (fun j => .pair (x j.1) (e (item xs j))) (fun j => p j.1 (item xs j))) :
    Fast src x (fun i => row e ((xs i).filter (p i))) := by
  have env := Fast.id (fun j : Slots xs => src j.1) (fun j => .pair (x j.1) (e (item xs j)))
  have step := test.branch (env.snd.some (e := e) (a' := item xs))
    (Fast.fixed _ _ (optional e none))
  refine (h.filterMap cap e (fun i => Option.guard (fun a => p i a)) ?_).congr ?_
  · refine step.congr ?_
    intro j
    cases he : p j.1 (item xs j) <;> simp [Option.guard,he]
  · intro i
    rw [List.filterMap_eq_filter]

end KMST.RAM
