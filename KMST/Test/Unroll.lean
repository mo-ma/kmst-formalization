import KMST.Test.Recipe

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Expand edges in attachment order, carrying a single set of credits.
In particular the first edge receives the full credit of its route. -/
namespace KMST.Test
open Growth

structure Bundle where
  ids : List Nat
  edges : List Edge

def unroll (q : Scale) (G : Graph) : List Edge → Bundle
  | [] => ⟨[],[]⟩
  | e :: es =>
    let old := unroll q G es
    let paid := reclaim q G old.ids e
    ⟨paid.charged ++ old.ids,paid.edges ++ old.edges⟩

structure Expanded (q : Scale) (G : Graph) (vs : List Nat) (es : List Edge)
    (b : Bundle) : Prop where
  lab : Labeled q G b.ids
  inside : b.edges ⊆ G.oriented
  cost : total Edge.weight b.edges ≤ total Edge.weight es + reward * total q.h b.ids
  joined : ∀ S : Nat → Bool, PrizeFlow.Flat b.edges S →
    ∀ x ∈ vs, ∀ y ∈ vs ++ b.ids, S x = S y

variable {G : Graph} {q : Scale} {es fs : List Edge} {vs : List Nat}
  {e : Edge} {b : Bundle} {p : Recovery}

private theorem paid_join {a b c d u v z : Rat} (one : a ≤ b + z*u) (two : c ≤ d + z*v) :
    a+c ≤ b+d+z*(u+v) := by grind

theorem Pays.agree (h : Pays q G b.ids e p) {S : Nat → Bool}
    (seen : ∀ v ∈ b.ids, S e.u = S v) (flat : PrizeFlow.Flat p.edges S) :
    S e.u = S e.v ∧ ∀ v ∈ p.charged, S e.u = S v := by
  let T := fun u => S e.u == S u
  have src : T e.u = true := by simp [T]
  have old : ∀ v ∈ b.ids, T v = true := fun _ hv => beq_iff_eq.mpr (seen _ hv)
  have closed : PrizeFlow.Flat p.edges T := fun a ha => by simp [T,flat a ha]
  obtain ⟨dst,all⟩ := h.reach T old src closed
  exact ⟨eq_of_beq dst,fun _ hv => eq_of_beq (all _ hv)⟩

theorem Expanded.add (h : Expanded q G vs es b) (old : e.u ∈ vs) (pay : Pays q G b.ids e p) :
    Expanded q G (e.v :: vs) (e :: es) ⟨p.charged ++ b.ids,p.edges ++ b.edges⟩ := by
  refine ⟨⟨List.nodup_append.mpr ⟨pay.labeled.nd,h.lab.nd,
      fun u hu _ hv eq => pay.away u hu (eq ▸ hv)⟩,?_⟩,?_,?_,?_⟩
  · intro u hu
    exact (List.mem_append.mp hu).elim (pay.labeled.mem u) (h.lab.mem u)
  · intro a ha
    exact (List.mem_append.mp ha).elim (fun hit => pay.input hit) (fun hit => h.inside hit)
  · simp only [total_append,total]
    exact paid_join pay.paid h.cost
  · intro S closed
    obtain ⟨first,rest⟩ := PrizeFlow.flat_append.mp closed
    have same := h.joined S rest _ old
    obtain ⟨ends,credit⟩ := pay.agree (b := b)
      (fun _ hv => same _ (List.mem_append_right _ hv)) first
    have yes : ∀ x ∈ e.v :: vs, S e.u = S x :=
      List.forall_mem_cons.mpr ⟨ends,fun _ hv => same _ (List.mem_append_left _ hv)⟩
    intro x hx y hy
    apply (yes _ hx).symm.trans
    rcases List.mem_append.mp hy with v|v
    · exact yes _ v
    rcases List.mem_append.mp v with new|prior
    · exact credit _ new
    · exact same _ (List.mem_append_right _ prior)

theorem Failed.unroll (f : Failed q G) (tree : Builds (change q G) vs es) :
    Expanded q G vs es (Test.unroll q G es) := by
  induction tree with
  | start hv =>
    refine ⟨⟨by simp [Test.unroll],by simp [Test.unroll]⟩,by simp [Test.unroll],?_,?_⟩
    · simp [Test.unroll,total,Rat.mul_zero,Rat.zero_add]
    · simp [Test.unroll]
  | attach _ he old _ ih => exact ih.add old (f.reclaimed he _)

theorem first_edge (q : Scale) (G : Graph) (fs : List Edge) (e : Edge) :
    items (recipe q G e) ⊆ (unroll q G (fs ++ [e])).ids ∧
    pool (recipe q G e) ⊆ (unroll q G (fs ++ [e])).edges := by
  induction fs with
  | nil =>
    change items _ ⊆ (reclaim q G [] e).charged ++ [] ∧ pool _ ⊆ (reclaim q G [] e).edges ++ []
    rw [reclaim_first];simp
  | cons _ _ ih =>
    exact ⟨fun _ h => List.mem_append_right _ (ih.1 h),fun _ h => List.mem_append_right _ (ih.2 h)⟩

end KMST.Test
