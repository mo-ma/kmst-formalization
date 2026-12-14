import KMST.Steiner.Schedule

namespace KMST.Steiner
set_option autoImplicit false

open Growth
local instance tuneDecompose : Tuning := numerical

variable {G : Graph} {e : Wire} {p q : List Wire} {r : Request}
  {A B C : Net} {X : List Nat} {u v w d : Nat}

variable {H z n m k : Nat} {c a b : Cluster} {vs ws : List Nat}

theorem Family.one (conn : Connected G) (hu : u < G.n) (hx : u ∈ X) :
    Family G X H [u] u 0 0 := by
  let start : Cluster := ⟨u,[],[],[]⟩
  refine ⟨u,fun _ => start,hu,?_,?_⟩
  · intro d _
    refine ⟨hx,List.nil_subset _,fun _ _ => rfl,by simp [Small,start],by simp [start],
      ?_,Nat.le_refl _,Nat.pow_pos (by decide),Nat.zero_le _⟩
    intro f _ v hv _
    rw [List.mem_singleton.mp hv]
  · have empty : batchCost G H (fun _ => start) = 0 := by
      apply total_zero
      intro d _
      simp only [start,score,Cluster.cost,total,phi_empty,reserve_nil,Rat.zero_add]
    rw [empty,self_free conn hu,Rat.zero_add]
    exact Rat.le_refl

theorem Family.lift {L R : Rat} (h : Family G X H vs v n L) (le : n ≤ m)
    (inc : ∀ i ∈ ws, i ∈ X → i ∈ vs)
    (price : ∀ w, w < G.n → L + lengthOf G (u,w) ≤ R + lengthOf G (v,w)) :
    Family G X H ws u m R := by
  obtain ⟨w,f,hw,ok,bound⟩ := h
  refine ⟨w,f,hw,?_,?_⟩
  · intro d hd
    have hh : Fits G X H vs w n (H-d) (H-d+1) (f d) := ok d hd
    exact { hh with count := Nat.le_trans hh.count le,
                    cover := fun g hg i hi hX => hh.cover g hg _ (inc _ hi hX) hX }
  · have := Rat.mul_le_mul_of_nonneg_left (price w hw) (factor_nn H)
    grind

def Marked (X vs : List Nat) := ∃ v ∈ vs, v ∈ X

theorem fork_family (conn : Connected G) (valid : X ⊆ List.range G.n) (pos : 0 < H)
    {es : List Edge} (tree : Fork u vs es) (sub : es ⊆ G.oriented) (hit : Marked X vs) :
    Family G X H vs u es.length (total Edge.weight es) := by
  induction tree with
  | leaf u =>
    obtain ⟨v,hv,hx⟩ := hit
    obtain rfl := List.mem_singleton.mp hv
    exact Family.one conn (List.mem_range.mp (valid hx)) hx
  | @join l r es fs t _ _ left right =>
    obtain ⟨ht,parts⟩ := List.cons_subset.mp sub
    have ll := left (List.Subset.trans (List.subset_append_left _ fs) parts)
    have rr := right (List.Subset.trans (List.subset_append_right es _) parts)
    simp only [total,total_append,List.length_cons,List.length_append]
    have cnn : 0 ≤ total Edge.weight es := total_nonneg (fun e _ => e.nonneg)
    have dnn : 0 ≤ total Edge.weight fs := total_nonneg (fun e _ => e.nonneg)
    have := t.nonneg
    by_cases a : Marked X l
    · by_cases b : Marked X r
      · exact Family.mergeBoth conn valid pos ht (ll a) (rr b)
      refine (ll a).lift (by omega) ?_ ?_
      · intro i hi hx
        exact (List.mem_append.mp hi).resolve_right (fun mem => b ⟨_,mem,hx⟩)
      · intro w _;grind
    · have b : Marked X r := by
        obtain ⟨v,hv,hx⟩ := hit
        exact ⟨v,(List.mem_append.mp hv).resolve_left (fun mem => a ⟨_,mem,hx⟩),hx⟩
      refine (rr b).lift (by omega) ?_ ?_
      · intro i hi hx
        exact (List.mem_append.mp hi).resolve_left (fun mem => a ⟨_,mem,hx⟩)
      · intro w hw
        have := via_edge conn ht hw
        grind

end KMST.Steiner
