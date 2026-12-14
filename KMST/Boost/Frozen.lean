import KMST.Boost.Activity

namespace KMST.Boost.Sync
open Growth Flow Augment
set_option autoImplicit false

local instance : Tuning := numerical
variable {i j : Input} {t u t' u' T U : Trace} {v a b d : Rat} {ss zs : List Site}
  {A X : List Nat} {S P : Nat → Bool} {w : Nat} {c q : Site} {n m : Nat}

def frozen (ss zs : List Site) (A : List Nat) (S : Nat → Bool) :=
  union (zs.filter (fun q => spent A S q && !ss.any (fun c => q.side c.owner)))

theorem frozen_closed (r : Burst j u zs a) (ss : List Site) (A : List Nat) (S : Nat → Bool) :
    Closed j u (frozen ss zs A S) := union_closed r List.filter_sublist.subset

theorem frozen_away (ss zs : List Site) (A : List Nat) (S : Nat → Bool) :
    Away A (frozen ss zs A S) := by
  intro w hw
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨q,hq,yes⟩ := List.any_eq_true.mp hit
  have no := (Bool.and_eq_true_iff.mp
    (Bool.and_eq_true_iff.mp (List.mem_filter.mp hq).2).1).2
  have some : A.any q.side = true := List.any_eq_true.mpr ⟨_,hw,yes⟩
  simp [some] at no

theorem frozen_sub (r : Burst j u zs a) (cl : Closed j u S)
    (hit : frozen ss zs A S w = true) : S w = true := by
  obtain ⟨q,hq,yes⟩ := List.any_eq_true.mp hit
  obtain ⟨mem,ok⟩ := List.mem_filter.mp hq
  exact (r.joined q mem S cl w yes).trans
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1

theorem Dominance.exhausted (h : Dominance i j v t u) (p : Pairing i j v)
    (l : Burst i t ss d) (r : Burst j u zs a) (A : List Nat) (S : Nat → Bool) :
    Dry i t (frozen ss zs A S) := by
  intro w hw hit av
  obtain ⟨q,hq,yes⟩ := List.any_eq_true.mp hit
  obtain ⟨mem,ok⟩ := List.mem_filter.mp hq
  obtain ⟨c,hc,seen⟩ := l.cover w hw av
  have owner := (l.joined c hc _ (h.closed p (r.sealed r.pos mem)) _ seen).symm.trans yes
  have some : ss.any (fun c => q.side c.owner) = true := List.any_eq_true.mpr ⟨_,hc,owner⟩
  simp [some] at ok

theorem History.next_sum (h : History i t) (l : Burst i t ss d) (cl : Closed i t S)
    (root : i.root ∈ A) (away : Away A S) (b : Rat) :
    mass (extend t ss b) (spent A S) =
      total (fun w => mass (extend t ss b) (owner i w)) (region i S) := by
  have eq : Growth.rate ss (spent A S) = Growth.rate ss (assigned i (region i S)) := by
    apply total_congr
    intro c hc
    rw [charge_eq l cl root away hc]
  rw [PrizeFlow.assigned_eq i _ (us := region i S) (List.Nodup.sublist List.filter_sublist List.nodup_range),
    mass_extend,mass_extend,h.sum _ cl A root away,eq]

theorem Dominance.frozen (h : Dominance i j v t u) (p : Pairing i j v)
    (l : Burst i t ss d) (r : Burst j u zs a)
    (nn : 0 ≤ b) (le : b ≤ a) (inc : i.fixed ⊆ A) (S : Nat → Bool) :
    let F := Sync.frozen ss zs A S
    mass (extend u zs b) (spent A F) ≤ (1+v)*mass (extend t ss b) (spent A F) := by
  intro F
  have cl : Closed j u F := frozen_closed r ss A S
  have away : Away A F := frozen_away _ _ _ _
  have dry := h.exhausted p l r A S
  have root : i.root ∈ A := inc List.mem_cons_self
  have hi := h.high.advance r nn le
  have af : Away j.fixed F := fun w hw => away w (inc (by rwa [← p.fixed]))
  rw [h.high.next_sum r cl (by rw [p.root];exact root) away,
    h.low.next_sum l (h.closed p cl) root away,← total_mul]
  have eq : region j F = region i F := by rw [region,region,p.vertices]
  rw [eq]
  apply PrizeFlow.sum_le
  intro w hw
  have paid := capped hi af (show w ∈ region j F by rwa [eq])
  rw [p.price] at paid
  exact Rat.le_trans paid (Rat.mul_le_mul_of_nonneg_left
    (Rat.le_trans (dry.bound hw) (mass_grows t ss nn _)) (Rat.le_of_lt p.pos))

end KMST.Boost.Sync
