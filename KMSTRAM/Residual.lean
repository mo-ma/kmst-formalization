import KMSTRAM.Inventory

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {u : ι → Input} {B z q : ι → Rat} {b : ι → Bool} {r : ι → Search.Result}
  {a : ι → Tree} {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel}

open Second Purchase

variable {G : ι → Graph} {T : ι → Table} {es : ι → List Edge} {e : ι → Edge}
  {v : ι → Nat} {l : ι → List Part} {d f : ι → Part}

structure Limited (G : Graph) (N : Nat) (p : Part) : Prop where
  count : p.edges.length ≤ N
  size : p.nodes.length = p.edges.length + 1
  inside : p.edges ⊆ G.oriented

structure Inventory (G : Graph) (N : Nat) (es : List Edge) (T : Table) : Prop where
  live : ∃ xs, Builds G xs es ∧ stock T xs + es.length ≤ N
  bound : ∀ v, Limited G N (T v)
  valid : ∀ v < G.n, ∀ u ∈ (T v).nodes, u < G.n

namespace Inventory

variable {A : Graph} {N r : Nat} {U : Table} {F : Edge} {us : List Nat} {ds : List Edge}

theorem init (b : Builds A us ds) : Inventory A ds.length ds unitPart :=
  ⟨⟨us,b,by simp [stock_unit]⟩,fun _ => ⟨Nat.zero_le _,rfl,by simp [unitPart]⟩,
    by simp [unitPart]⟩

theorem first (h : Inventory A N (F::ds) U) : F ∈ A.oriented ∧ F.u < A.n ∧ F.v < A.n := by
  obtain ⟨xs,b,_⟩ := h.live
  have hv := b.valid
  cases b with
  | attach tree he hu => exact ⟨he,tree.valid _ hu,hv _ List.mem_cons_self⟩

theorem joined (h : Inventory A N (F::ds) U) : ∀ v ∈ (merged U F).nodes, v < A.n :=
  List.forall_mem_append.mpr ⟨h.valid _ h.first.2.1,h.valid _ h.first.2.2⟩

theorem next (h : Inventory A N (F::ds) U) (price : Rat) :
    Inventory A N ds (updatePart price U F) := by
  have good := h.first
  obtain ⟨xs,b,cap⟩ := h.live
  cases b with
  | @attach xs _ _ tree he hu fresh =>
    have eq : stock U (F.v::xs) = (U F.v).edges.length + stock U xs := by simp [stock]
    rw [eq,List.length_cons] at cap
    unfold updatePart
    split
    · exact ⟨⟨xs,tree,by omega⟩,h.bound,h.valid⟩
    split
    · have st := stock_store tree.distinct hu U (unitPart F.u)
      rw [show (unitPart F.u).edges.length = 0 by rfl] at st
      refine ⟨⟨xs,tree,by omega⟩,?_,?_⟩
      · intro v;rw [store];split
        · exact ⟨Nat.zero_le _,rfl,by simp [unitPart]⟩
        · exact h.bound _
      · intro v hv;rw [store];split
        · simpa [unitPart] using good.2.1
        · exact h.valid v hv
    · have size : (merged U F).edges.length = (U F.u).edges.length + (U F.v).edges.length + 1 :=
        by simp [merged,Purchase.join]
      have st := stock_store tree.distinct hu U (merged U F)
      have cost := stock_le hu U
      refine ⟨⟨xs,tree,by omega⟩,?_,?_⟩
      · intro v;rw [store];split
        · refine ⟨by omega,?_,List.cons_subset.mpr ⟨he,List.append_subset.mpr
            ⟨(h.bound _).inside,(h.bound _).inside⟩⟩⟩
          simp only [merged,Purchase.join,List.length_append,List.length_cons,(h.bound _).size]
          omega
        · exact h.bound _
      · intro v hv;rw [store];split
        · exact h.joined
        · exact h.valid v hv

theorem nodes (h : Inventory A N ds U) (price : Rat) (hr : r < A.n) :
    ∀ b ∈ group price r ds U, ∀ v ∈ b.nodes, v < A.n := by
  induction ds generalizing U with
  | nil => simpa [group] using h.valid r hr
  | cons f ds ih =>
    rw [group_step,List.forall_mem_append]
    refine ⟨?_,ih (h.next _)⟩
    unfold releasePart
    split
    · simpa using h.valid _ h.first.2.2
    split
    · simpa using h.joined
    · simp

end Inventory

theorem root_ok {A : Graph} {us : List Nat} {ds : List Edge} (b : Builds A us ds) :
    Purchase.root us < A.n := by
  induction b with
  | start h => simpa [Purchase.root] using h
  | attach prev _ _ _ ih => rw [root_tail prev];exact ih

theorem split_nodes {A : Graph} {b : Tree} (h : Builds A b.vertices b.edges) (price : Rat) :
    ∀ d ∈ splitTree price b, ∀ v ∈ d.nodes, v < A.n :=
  (Inventory.init h).nodes price (root_ok h)

end KMST.RAM
