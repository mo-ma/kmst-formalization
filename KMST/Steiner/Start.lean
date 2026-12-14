import KMST.Steiner.Moves

namespace KMST.Steiner
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable {G : Graph} {X : List Nat} {A B C : Net} {u v H t : Nat} {r : Request}

def star (u : Nat) (X : List Nat) : Net :=
  X.map (fun v => ⟨(u,v),[(u,v)]⟩)

theorem star_ok (valid : X ⊆ List.range G.n) (root : u ∈ X) :
    Sound G X (star u X) := by
  refine ⟨?_,?_,?_⟩
  · intro r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact ⟨mem_pairs.mpr ⟨root,hv⟩,List.cons_subset.mpr
      ⟨mem_wires.mpr ⟨List.mem_range.mp (valid root),List.mem_range.mp (valid hv)⟩,List.nil_subset _⟩,
      fun z hz => hz _ List.mem_cons_self⟩
  · intro z hz a ha b hb
    have eq (v : Nat) (hv : v ∈ X) : z u = z v :=
      same_map.mp hz _ (List.mem_map.mpr ⟨v,hv,rfl⟩)
    exact (eq a ha).symm.trans (eq b hb)
  · intro r hr
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hr
    exact (by decide : 1 ≤ depth levels)

theorem star_bound (conn : Connected G) (root : u ∈ X)
    {J : Tree} (built : Builds G J.vertices J.edges) (cover : X ⊆ J.vertices) :
    phi G (star u X) ≤ X.length * J.cost := by
  have hu := cover root
  clear root
  induction X with
  | nil => simp [star,phi_empty,Rat.zero_mul]
  | cons v X ih =>
    obtain ⟨hv,sub⟩ := List.cons_subset.mp cover
    have a := ih sub
    have b := Test.diameter conn built hu hv
    have l := phi_add G [⟨(u,v),[(u,v)]⟩] (star u X)
    rw [phi_single (mem_wires.mpr ⟨built.valid _ hu,built.valid _ hv⟩)] at l
    change phi G ([⟨(u,v),[(u,v)]⟩] ++ star u X) ≤ _
    change lengthOf G (u,v) ≤ J.cost at b
    rw [List.length_cons]
    grind

def walk (G : Graph) (X : List Nat) (u : Nat) : Nat → Net
  | 0 => reprice G (star u X)
  | k+1 => advance G X (walk G X u k)

theorem walk_order (G : Graph) (X : List Nat) (u t : Nat) :
    Ordered (toll G (walk G X u t)) (walk G X u t) := by
  cases t <;> exact reprice_ordered _ _

theorem walk_ok (valid : X ⊆ List.range G.n) (root : u ∈ X) (t : Nat) :
    Sound G X (walk G X u t) ∧ (walk G X u t).length ≤ X.length + t * width levels := by
  induction t with
  | zero =>
    rw [walk,(reprice_perm _ _).length_eq]
    exact ⟨(star_ok valid root).permute (reprice_perm _ _),by simp only [star,List.length_map,
      Nat.zero_mul,Nat.add_zero,Nat.le_refl]⟩
  | succ t ih =>
    obtain ⟨ok,size⟩ := ih.1.advance_ok
    rw [walk,Nat.succ_mul,← Nat.add_assoc]
    exact ⟨ok,Nat.le_trans size (Nat.add_le_add_right ih.2 _)⟩

end KMST.Steiner
