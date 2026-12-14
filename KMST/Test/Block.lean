import KMST.Test.Direct

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Group credits into complete blocks by total weight. Each complete
block costs at least twice the upper label bound after credits. A
partial block is left uncredited when a route terminates. -/
namespace KMST.Test
open Growth PrizeFlow

def reward := explicit.alpha - 2*explicit.xi
def multiplier : Rat := 2 * resolution
def threshold (q : Scale) := multiplier*q.upper
def fee (q : Scale) := 4*threshold q
def window : Nat := shiftsCount

def Scale.Bounded (q : Scale) (G : Graph) :=
  q.Valid G ∧ ∀ us, Labeled q G us → total q.h us ≤ 2*threshold q → us.length ≤ q.cap

def adjusted (q : Scale) (us : List Nat) (es : List Edge) :=
  total Edge.weight es - reward * total q.h us

variable {q : Scale} {G : Graph} {us : List Nat} {es : List Edge} {u v : Nat}
  {t : Tree}

theorem reward_pos : 0 < reward := by
  have := parameters_valid.gamma_gt_one
  have := parameters_valid.xiLo
  unfold Parameters.gamma at *
  unfold reward
  grind
theorem reward_le : reward ≤ 2 := by have := parameters_valid.xiLo;have := parameters_valid.alphaHi;unfold reward;grind
theorem reward_alpha : reward ≤ explicit.alpha := by have := parameters_valid.xiLo;unfold reward;grind
theorem alpha_pos : 0 < explicit.alpha := by have := parameters_valid.alphaLo;grind
theorem alpha_le : explicit.alpha ≤ 2 := Rat.le_of_lt parameters_valid.alphaHi
theorem reward_margin : (explicit.alpha - reward) * multiplier = 4 := by
  unfold reward multiplier
  rw [show (explicit.alpha-(explicit.alpha-2*explicit.xi))*(2*resolution) =
    4*((resolution:Rat)*explicit.xi) by grind,resolution_xi,Rat.mul_one]

theorem multiplier_gt : 1 < multiplier := by
  have := resolution_rat
  unfold multiplier
  grind

theorem Scale.Valid.pos (ok : q.Valid G) : 0 < threshold q :=
  Rat.mul_pos (by have := multiplier_gt;grind) ok.2.2.1

theorem Labeled.nonnegative (lab : Labeled q G us) (ok : q.Valid G) : 0 ≤ total q.h us :=
  total_nonneg (fun _ h => Rat.le_of_lt (lab.each ok h).1)

theorem Rejects.rooted (no : Rejects q G) (ok : q.Valid G) (lab : Labeled q G us)
    (size : us.length ≤ q.cap) (join : Joins G (q.root :: us) t) :
    reward * total q.h us ≤ t.cost := by
  by_cases empty : us = []
  · rw [empty,total,Rat.mul_zero];exact t.nonneg
  let E : PrizeFlow.Set := ⟨q.root,us⟩
  have valid : E.nodes ⊆ List.range G.n :=
    List.cons_subset.mpr ⟨List.mem_range.mpr ok.1,lab.sub⟩
  have perm : admissible q E :=
    ⟨List.nodup_cons.mpr ⟨lab.away ok,lab.nd⟩,empty,fun _ h => (lab.mem _ h).2,.inl rfl⟩
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right reward_alpha (lab.nonnegative ok))
    (Rat.le_of_lt (no _ valid size perm _ join))

theorem Rejects.unrooted (no : Rejects q G) (ok : q.Valid G) (lab : Labeled q G us)
    (size : us.length ≤ q.cap) (join : Joins G us t) :
    explicit.alpha * (total q.h us - q.upper) ≤ t.cost := by
  have nn := t.nonneg
  have low := ok.2.2.1
  have pos := alpha_pos
  by_cases empty : us = []
  · rw [empty,total]
    have := Rat.mul_pos pos low
    grind
  obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨a,sel,_⟩ := has_least (fun v => - q.h v) hv
  obtain ⟨ha,best⟩ := least_some sel
  let E : PrizeFlow.Set := ⟨a,us.erase a⟩
  have perm : us.Perm E.nodes := List.perm_cons_erase ha
  have rem : E.rest ⊆ us := List.erase_subset
  have eq : total q.h us = q.h a + total q.h E.rest := by
    rw [total_perm _ perm,PrizeFlow.Set.nodes,total]
  have bound := (lab.each ok ha).2
  have le : explicit.alpha * total q.h E.rest ≤ t.cost := by
    by_cases single : E.rest = []
    · rw [single,total,Rat.mul_zero];exact nn
    have allow : admissible q E := by
      refine ⟨perm.nodup_iff.mp lab.nd,single,fun _ h => (lab.mem _ (rem h)).2,
        .inr ⟨(lab.mem _ ha).2,?_⟩⟩
      intro u hu
      have := best _ (rem hu)
      change q.h u ≤ q.h a
      grind
    have len : E.rest.length ≤ q.cap := Nat.le_trans (List.length_erase_le ..) size
    exact Rat.le_of_lt (no E (List.Subset.trans perm.symm.subset lab.sub) len allow t
      ⟨join.1,List.Subset.trans perm.symm.subset join.2⟩)
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (by grind) (Rat.le_of_lt pos)) le

private theorem gap (a b w c s : Rat) (price : a*(w-s) ≤ c)
    (extra : 4*s ≤ (a-b)*w) (cap : a*s ≤ 2*s) : 2*s ≤ c-b*w := by
  rw [show (a-b)*w = a*w-b*w by grind] at extra
  rw [show a*(w-s) = a*w-a*s by grind] at price
  grind

theorem Rejects.full (no : Rejects q G) (ok : q.Bounded G) (lab : Labeled q G us)
    (weight : threshold q ≤ total q.h us) (small : total q.h us ≤ 2*threshold q)
    (join : Joins G us t) : 2*q.upper ≤ t.cost - reward * total q.h us := by
  have price := no.unrooted ok.1 lab (ok.2 _ lab small) join
  have extra := Rat.mul_le_mul_of_nonneg_left weight
    (show 0 ≤ explicit.alpha - reward by have := reward_alpha;grind)
  have m : (explicit.alpha - reward) * threshold q = 4 * q.upper :=
    (Rat.mul_assoc _ multiplier _).symm.trans (congrArg (· * q.upper) reward_margin)
  rw [m] at extra
  have cap := Rat.mul_le_mul_of_nonneg_right alpha_le (Rat.le_of_lt ok.1.2.2.1)
  exact gap _ _ _ _ _ price extra cap

end KMST.Test
