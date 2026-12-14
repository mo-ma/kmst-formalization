import KMST.Boost.Attach

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable {X : List Nat} {a b c : Nat → Nat} {u v w : Nat}
    {S R : State} {i : Input}

variable [f : Funding] {ev : Alarm}

theorem edgeMerge (h : Invariant i S) (run : next i S = some ev)
    {e : Edge} (key : ev.item = .edge e) : Merge S (step i S ev) e.u e.v := by
  have ne := (step_tight h.dual run key).2.1
  refine ⟨ne,?_,?_,?_⟩
  · intro x y
    simp only [step,key,recolor]
    split <;> split <;> grind
  · simp [step,key]
  · intro a q closed eq
    exact closed e (by simp [step,key]) eq

theorem Anchors.stepForward (h : Anchors X S a) (ok : Invariant i S)
    (r : next i S = some ev) :
    ∃ d : Nat → Nat, (∀ p ∈ X, d p = p) ∧ Anchors X (step i S ev) (d ∘ a) := by
  cases key : ev.item with
  | edge e => exact (edgeMerge ok r key).advance h
  | payer w =>
    refine ⟨id,fun _ _ => rfl,?_⟩
    obtain ⟨fixed,localTo,compat,paths⟩ := h
    refine ⟨fixed,?_,?_,?_⟩
    · simpa only [step,key,recolor,Function.id_comp] using localTo
    · simpa only [step,key,recolor,Function.id_comp] using compat
    · simpa only [step,key,Function.id_comp] using paths

theorem final_anchors (i : Input) (X : List Nat) :
    ∃ a, Anchors X (run i) a ∧ ∀ p ∈ (run i).phases, Compatible X p.label a := by
  have loop (n : Nat) (S : State) (ok : Invariant i S) (a : Nat → Nat) (h : Anchors X S a)
      (hist : ∀ p ∈ S.phases, Compatible X p.label a) :
      ∃ g, Anchors X (iterate i n S) g ∧
        ∀ p ∈ (iterate i n S).phases, Compatible X p.label g := by
    induction n generalizing S a with
    | zero => exact ⟨a,h,hist⟩
    | succ n ih =>
      rw [iterate]
      cases ev : next i S with
      | none => exact ⟨a,h,hist⟩
      | some b =>
        obtain ⟨d,fix,later⟩ := h.stepForward ok ev
        refine ih _ (ok.stepInv ev) _ later ?_
        intro p hp
        rcases List.mem_cons.mp hp with rfl|mem
        · exact h.current.lift d fix
        · exact (hist _ mem).lift d fix
  exact loop _ initial (inv_start i) id (Anchors.start X) (by simp [initial])

theorem Anchors.image (h : Anchors X (run i) a) (conn : Connected i.G) (root : i.root ∈ X)
    (hw : w ∈ i.vertices) : a w ∈ X := by
  have same := joined conn (run_spec i).2.1 w (List.mem_range.mp hw)
  exact (h.current.inPlace _ ⟨i.root,root,same.symm⟩).1

end KMST.Boost.Predicted
