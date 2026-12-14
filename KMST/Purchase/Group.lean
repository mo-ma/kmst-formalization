import KMST.Purchase.Part

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Edge and vertex coverage, price, and number of released parts. -/
namespace KMST.Purchase
open Growth

variable {G : Graph} {X xs : List Nat} {es : List Edge} {h : Rat} {T : Table} {v : Nat}

def Covers (T : Table) (xs : List Nat) (ps : List Part) :=
  ∀ w ∈ xs, (T w).nodes ⊆ ps.flatMap Part.nodes

theorem root_tail (tree : Builds G xs es) (v : Nat) : root (v::xs) = root xs := by
  have len := tree.count
  cases xs with
  | nil => simp at len
  | cons => rw [root,root,List.getLast?_cons_cons]

theorem group_spec (tree : Builds G xs es) (pos : 0 < h) (ok : Residual G X xs h T) :
    let ps := group h (root xs) es T
    Grouped G X h (budgetLeft T xs es) (es.length+1) ps ∧ Covers T xs ps := by
  induction tree generalizing T with
  | @start v valid =>
    simp only [group,root,List.getLast?_singleton,Option.getD_some]
    have sound := ok.sound v List.mem_cons_self
    have small := ok.small v List.mem_cons_self
    have nn := nonneg (T v)
    refine ⟨⟨by simpa using sound,?_,?_,?_,Nat.le_refl _⟩,?_⟩
    · simp;grind
    · simp only [budgetLeft,total];grind
    · simp only [List.length_cons,List.length_nil,budgetLeft,total];grind
    · simp [Covers]
  | @attach xs es e tree he hu fresh ih =>
    simp only [root_tail tree,group,List.length_cons]
    have tail := ok.tail
    have child := ok.sound e.v List.mem_cons_self
    have childSmall := ok.small e.v List.mem_cons_self
    have parent := tail.sound e.u hu
    have parentSmall := tail.small e.u hu
    have left := tail.center _ hu
    have right := ok.center _ List.mem_cons_self
    have val : budgetLeft T (e.v::xs) (e::es) = budgetLeft T xs es + e.weight + (T e.v).cost := by
      simp only [budgetLeft,total];grind
    by_cases heavy : h ≤ e.weight
    · rw [if_pos heavy]
      obtain ⟨prev,cover⟩ := ih tail
      have := nonneg (T e.v)
      refine ⟨prev.release child (by grind) (by grind) (by grind),?_⟩
      intro w hw u mem
      rw [List.flatMap_cons]
      rcases List.mem_cons.mp hw with rfl|hw
      · exact List.mem_append_left _ mem
      · exact List.mem_append_right _ (cover w hw mem)
    rw [if_neg heavy]
    let p := join e (T e.u) (T e.v)
    have jp : Sound G X p := join_sound parent child he left right
    have price : p.cost = e.weight + ((T e.u).cost + (T e.v).cost) := join_cost _ _ _
    by_cases full : h ≤ p.cost
    · rw [if_pos full]
      have singleton : Sound G X (unitPart e.u) := unit_sound (by have hv := parent.inside parent.center;rw [left] at hv;exact hv)
      have unit : (unitPart e.u).cost = 0 := rfl
      obtain ⟨prev,cover⟩ := ih (tail.update (v := e.u) singleton rfl (by rw [unit];exact pos))
      have fee := update_price tree.distinct hu es T (unitPart e.u)
      refine ⟨prev.release jp (by grind) (by grind) (by grind),?_⟩
      intro w hw u mem
      rw [List.flatMap_cons]
      rcases List.mem_cons.mp hw with eq|hw
      · subst w;exact List.mem_append_left _ (List.mem_append_right _ mem)
      by_cases eq : w = e.u
      · subst w;exact List.mem_append_left _ (List.mem_append_left _ mem)
      · exact List.mem_append_right _ (cover _ hw (by rw [store,if_neg eq];exact mem))
    · rw [if_neg full]
      have small : p.cost < h := by grind
      obtain ⟨prev,cover⟩ := ih (tail.update (v := e.u) jp rfl small)
      have fee := update_price tree.distinct hu es T p
      have same : budgetLeft T (e.v::xs) (e::es) = budgetLeft (store T e.u p) xs es := by grind
      rw [same]
      refine ⟨⟨prev.sound,prev.small,prev.sum,prev.count,Nat.le.step prev.length⟩,?_⟩
      intro w hw u mem
      rcases List.mem_cons.mp hw with eq|hw
      · subst w;apply cover _ hu;rw [store,if_pos rfl];exact List.mem_append_right _ mem
      by_cases eq : w = e.u
      · subst w;apply cover _ hu;rw [store,if_pos rfl];exact List.mem_append_left _ mem
      · exact cover _ hw (by rw [store,if_neg eq];exact mem)

theorem split_spec {t : Tree} (tree : Builds G t.vertices t.edges) (pos : 0 < h) :
    Grouped G t.vertices h t.cost t.vertices.length (splitTree h t) ∧
      ∀ w, w ∈ (splitTree h t).flatMap Part.nodes ↔ w ∈ t.vertices := by
  have init : Residual G t.vertices t.vertices h unitPart :=
    ⟨fun _ hw => unit_sound hw,fun _ _ => rfl,fun _ _ => pos⟩
  obtain ⟨ok,cover⟩ := group_spec tree pos init
  have price : budgetLeft unitPart t.vertices t.edges = t.cost := by
    unfold budgetLeft
    rw [total_zero (f := fun v => (unitPart v).cost) (fun _ _ => rfl),Rat.add_zero];rfl
  rw [price,← tree.count] at ok
  refine ⟨ok,?_⟩
  intro w
  constructor
  · intro hw
    obtain ⟨p,hp,inside⟩ := List.mem_flatMap.mp hw
    exact (ok.sound p hp).inside inside
  · intro hw;exact cover w hw List.mem_cons_self

end KMST.Purchase
