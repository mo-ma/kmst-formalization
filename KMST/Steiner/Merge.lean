import KMST.Steiner.Cluster

namespace KMST.Steiner
set_option autoImplicit false

open Growth
local instance tuneMerge : Tuning := numerical

variable {G : Graph} {e : Wire} {p q : List Wire} {r : Request}
  {A B C : Net} {X : List Nat} {u v w d : Nat}

variable {H z n m k : Nat} {c a b : Cluster} {vs ws : List Nat}

def merge (a b c : Cluster) : Cluster :=
  ⟨c.tip,c.trail,unite a.active b.active a.trail b.trail (a.tip,b.tip),a.done ++ b.done⟩

theorem Fits.combine (ha : Fits G X H vs u n z (z+2) a) (hb : Fits G X H ws u m z (z+2) b)
    (le : z ≤ H) (pick : c = a ∨ c = b) :
    Fits G X H (vs ++ ws) u (n+m) (z+1) (z+2) (merge a b c) := by
  have sz : (merge a b c).active.length + 1 ≤ 2^(z+1) := by
    have := ha.size
    have := hb.size
    simp only [merge,unite,List.length_cons,List.length_append,Nat.pow_succ]
    omega
  refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,sz,?_⟩
  · rcases pick with rfl | rfl
    · exact ha.terminal
    · exact hb.terminal
  · rcases pick with rfl | rfl
    · exact ha.trail
    · exact hb.trail
  · rcases pick with rfl | rfl
    · exact ha.route
    · exact hb.route
  · exact Nat.le_trans (Nat.le_trans (Nat.le_succ _) sz)
      (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ le))
  · simp only [merge,unite,List.forall_mem_cons,List.forall_mem_append]
    refine ⟨⟨⟨mem_pairs.mpr ⟨ha.terminal,hb.terminal⟩,List.append_subset.mpr
      ⟨ha.trail,hb.trail⟩,?_⟩,?_⟩,ha.valid.2,hb.valid.2⟩
    · intro f hf
      obtain ⟨l,r⟩ := same_append.mp hf
      exact (ha.route f l).symm.trans (hb.route f r)
    · have := ha.short
      have := hb.short
      simp only [List.length_append,depth]
      omega
  · exact List.forall_mem_append.mpr ⟨ha.closed,hb.closed⟩
  · intro f hf t ht inX
    simp only [Cluster.links,merge,unite,List.flatten_append,List.cons_append,List.map_cons,
      List.map_append,same_cons,same_append] at hf
    obtain ⟨edge,⟨al,bl⟩,ar,br⟩ := hf
    have left : Same a.links f := by
      rw [Cluster.links,List.map_append,same_append];exact ⟨al,ar⟩
    have right : Same b.links f := by
      rw [Cluster.links,List.map_append,same_append];exact ⟨bl,br⟩
    have h : f c.tip = f a.tip := pick.elim (fun e => by rw [e]) (fun e => by rw [e];exact edge.symm)
    refine h.trans ?_
    rcases List.mem_append.mp ht with l | r
    · exact ha.cover f left _ l inX
    · exact edge.trans (hb.cover f right _ r inX)
  · simpa only [merge,List.length_append] using Nat.add_le_add ha.count hb.count
  · rcases pick with rfl | rfl
    · exact ha.short
    · exact hb.short

theorem merge_bound (G : Graph) (a b : Cluster) (d : Nat) :
    ∃ c, (c = a ∨ c = b) ∧
      (merge a b c).cost G (carry d) ≤ a.cost G (credit d) + b.cost G (credit d) := by
  have h := promote G d a.active b.active a.trail b.trail (a.tip,b.tip)
  by_cases ok : (merge a b a).cost G (carry d) ≤ a.cost G (credit d) + b.cost G (credit d)
  · exact ⟨a,.inl rfl,ok⟩
  refine ⟨b,.inr rfl,?_⟩
  simp only [merge,Cluster.cost,total_append] at *
  grind

end KMST.Steiner
