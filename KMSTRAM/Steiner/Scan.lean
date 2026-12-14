import KMSTRAM.Steiner.Order
import KMSTRAM.Steiner.Catalog

namespace KMST.Steiner
set_option autoImplicit false

abbrev SweepState := List Wire × Net

def sweepStep (s : SweepState) (r : Request) : SweepState :=
  (r.link :: s.1, if Tied s.1 r.link then s.2 else r :: s.2)

theorem sweep_eq (A : Net) (p : List Wire) (C : Net) :
    A.foldl sweepStep (p,C) = ((A.map Request.link).reverse ++ p, (keep p A).reverse ++ C) := by
  induction A generalizing p C with
  | nil => rfl
  | cons r A ih =>
    rw [List.foldl_cons,sweepStep,ih,keep]
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    split <;> simp

theorem keep_le (p : List Wire) (A : Net) :
    (keep p A).length ≤ A.length ∧ keep p A ⊆ A := by
  obtain ⟨C,perm,_⟩ := bill (fun _ => 0) p A
  have eq := perm.length_eq
  rw [List.length_append] at eq
  exact ⟨by omega,(List.subset_append_left _ _).trans perm.symm.subset⟩

def Links (G : Graph) (A : Net) := ∀ r ∈ A, r.link ∈ wires G

theorem Links.map {G : Graph} {A : Net} (h : Links G A) : A.map Request.link ⊆ wires G := by
  intro e he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  exact h _ hr

theorem Links.of_good {G : Graph} {A : Net} {X : List Nat}
    (valid : X ⊆ List.range G.n) (good : Good G X A) : Links G A :=
  fun _ hr => RAM.pair_valid valid (good _ hr).1

theorem sweep_bounds {G : Graph} {A : Net} {p : List Wire}
    (links : Links G A) (valid : p ⊆ wires G) (short : Bounded A) (t : Nat) :
    let s := (A.take t).foldl sweepStep (p,[])
    s.1 ⊆ wires G ∧ s.1.length ≤ A.length + p.length ∧
    Bounded s.2 ∧ s.2.length ≤ A.length := by
  rw [sweep_eq]
  have sub := List.take_subset t A
  have len : (A.take t).length ≤ A.length := by rw [List.length_take];exact Nat.min_le_right _ _
  obtain ⟨h,k⟩ := keep_le p (A.take t)
  refine ⟨?_,?_,?_,?_⟩
  · intro e he
    rcases List.mem_append.mp he with h | h
    · exact links.map (List.mem_map.mpr (by
        obtain ⟨r,hr,eq⟩ := List.mem_map.mp (List.mem_reverse.mp h)
        exact ⟨r,sub hr,eq⟩))
    · exact valid h
  · simp only [List.length_append,List.length_reverse,List.length_map]
    exact Nat.add_le_add_right len _
  · intro r hr
    simp only [List.append_nil,List.mem_reverse] at hr
    exact short _ (sub (k hr))
  · simp only [List.append_nil,List.length_reverse]
    exact Nat.le_trans h len
end KMST.Steiner
