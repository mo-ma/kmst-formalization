import KMST.Parameters

/-! Rational upper bounds for the limiting factor. Each accuracy request
selects constants before the program or its inputs are quantified. -/
namespace KMST.Accuracy
set_option autoImplicit false

theorem den_lower {x : Rat} (pos : 0 < x) : 1 ≤ (x.den:Rat) * x := by
  have eq := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at eq
  have den := Rat.natCast_pos.mpr x.den_pos
  have e : x * x.den = (x.num.natAbs:Rat) := by
    rw [← Rat.intCast_natCast x.num.natAbs, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (Rat.le_of_lt pos))]
    exact (congrArg (· * (x.den:Rat)) eq.symm).trans (Rat.div_mul_cancel (by grind))
  have a : (0:Rat) < x.num.natAbs := e ▸ Rat.mul_pos pos den
  have b : 0 < x.num.natAbs := Rat.natCast_pos.mp a
  rw [Rat.mul_comm,e]
  exact Rat.natCast_le_natCast.mpr (show 1 ≤ x.num.natAbs from b)

theorem resolution_for {g : Rat} (pos : 0 < g) :
    ∃ (m : Nat) (e : Rat), 2 ≤ m ∧ (m:Rat)*e = 1 ∧
      0 < e ∧ e < 1/10000 ∧ 100*e < g := by
  let m := 10001 + 101*g.den
  let e := 1/(m:Rat)
  have lo : 10000 < m := by unfold m;omega
  have high : (10000:Rat) < m := Rat.natCast_lt_natCast.mpr lo
  have mpos : (0:Rat) < m := by grind
  have eq : (m:Rat)*e = 1 := by rw [Rat.mul_comm];exact Rat.div_mul_cancel (by grind)
  have ep : 0 < e := (Rat.lt_div_iff mpos).mpr (by grind)
  have bound := Rat.mul_lt_mul_of_pos_right high ep
  have gap : (100:Rat) < (m:Rat)*g := by
    have le : 101 * (g.den:Rat) ≤ m := by
      have p := Rat.natCast_le_natCast.mpr (show 101*g.den ≤ m by unfold m;omega)
      rw [Rat.natCast_mul] at p
      exact p
    have v := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt pos)
    rw [Rat.mul_assoc] at v
    have := den_lower pos
    grind
  refine ⟨m,e,by omega,eq,ep,by grind,?_⟩
  have v := Rat.mul_lt_mul_of_pos_right gap ep
  rw [show (m:Rat)*g*e = ((m:Rat)*e)*g by grind,eq,Rat.one_mul] at v
  exact v

variable {a e u : Rat}

theorem valid (low : 7/5 ≤ a) (high : a ≤ 3/2)
    (pos : 0 < e) (small : e < 1/10000) :
    Parameters.Valid ⟨a,e,e⟩ := by
  have one : 5/4 < a-4*e := by grind
  have rp : 0 < 1/(a-4*e) := (Rat.lt_div_iff (by grind)).mpr (by grind)
  have rh : 1/(a-4*e) < 4/5 := (Rat.div_lt_iff (by grind)).mpr (by grind)
  have l := Rat.mul_le_mul_of_nonneg_right (show 1/4 ≤ 1-a/2 by grind)
      (show 0 ≤ 1-1/(a-4*e) by grind)
  have h := Rat.mul_le_mul_of_nonneg_left (show 1-1/(a-4*e) ≤ 1 by grind)
      (show 0 ≤ 1-a/2 by grind)
  constructor <;> simp only [Parameters.d,Parameters.kappa,Parameters.beta,Parameters.gamma] <;> grind

private theorem identity (a e : Rat) (nz : a-4*e ≠ 0) :
    3 * ((1+2*a/3) - Parameters.ratio ⟨a,e,e⟩) * (a-4*e) =
      a*a - 2 - 4*e*(a-1) - 60*e*(a-4*e) := by
  have eq : (1 / (a-4*e)) * (a-4*e) = 1 := Rat.div_mul_cancel nz
  have extra := congrArg (fun z => (a-2)*z) eq
  simp only [Parameters.ratio,Parameters.d,Parameters.kappa,Parameters.beta,Parameters.gamma]
  grind

theorem ratio (low : 7/5 ≤ a) (high : a ≤ 3/2) (pos : 0 < e)
    (small : e < 1/10000) (gap : 100*e < a*a-2) :
    Parameters.ratio ⟨a,e,e⟩ < 1+2*a/3 := by
  have h := Rat.mul_le_mul_of_nonneg_left (show a-1 ≤ 1/2 by grind)
    (show 0 ≤ 4*e by grind)
  have g := Rat.mul_le_mul_of_nonneg_left (show a-4*e ≤ 3/2 by grind)
    (show 0 ≤ 60*e by grind)
  have eq := identity a e (by grind)
  have price : 0 < 3 * ((1+2*a/3) - Parameters.ratio ⟨a,e,e⟩) * (a-4*e) := by
    rw [eq];grind
  apply Classical.byContradiction
  intro no
  have bad := Rat.mul_le_mul_of_nonneg_right
    (show 3 * ((1+2*a/3) - Parameters.ratio ⟨a,e,e⟩) ≤ 0 by grind)
    (show 0 ≤ a-4*e by grind)
  grind

/-- Strict rational upper cut of 1 + 2 √2 / 3. Both inequalities matter
to distinguish the positive square root. -/
def Above (R : Rat) := 1 < R ∧ 8 < 9*(R-1)*(R-1)

theorem choose {R : Rat} (request : Above R) : ∃ p : Tuning, p.goal = R := by
  let u := 3*(R-1)/2
  have uPos : 0 < u := by unfold u;have := request.1;grind
  have uSquare : 2 < u*u := by unfold u;have := request.2;grind
  have uLo : 7/5 ≤ u := by
    apply Classical.byContradiction
    intro no
    have := Rat.mul_le_mul_of_nonneg_right (show u ≤ 7/5 by grind) (Rat.le_of_lt uPos)
    grind
  let a := if u ≤ 3/2 then u else 3/2
  have low : 7/5 ≤ a := by unfold a;split <;> grind
  have high : a ≤ 3/2 := by unfold a;split <;> grind
  have gap : 0 < a*a-2 := by unfold a;split <;> grind
  have le : a ≤ u := by unfold a;split <;> grind
  obtain ⟨m,x,large,one,pos,small,room⟩ := resolution_for gap
  have best := ratio low high pos small room
  have lt : Parameters.ratio ⟨a,x,x⟩ < R := by unfold u at le;grind
  exact ⟨⟨⟨a,x,x⟩,R,m,valid low high pos small,one,rfl,large,Rat.le_of_lt request.1,lt⟩,rfl⟩

/-- A finite grid crosses the positive root. The last point before
the crossing is a rational lower certificate for √2. -/
private theorem crossing (δ : Rat) (positive : 0 < δ) (n : Nat)
    (high : 2 < ((n:Rat)*δ) * ((n:Rat)*δ)) :
    ∃ s : Rat, 0 ≤ s ∧ s*s ≤ 2 ∧ 2 < (s+δ)*(s+δ) := by
  induction n with
  | zero =>
    change 2 < ((0:Rat)*δ)*(0*δ) at high
    grind
  | succ n ih =>
    by_cases test : 2 < ((n:Rat)*δ) * ((n:Rat)*δ)
    · exact ih test
    refine ⟨(n:Rat)*δ,Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt positive),by grind,?_⟩
    rw [Rat.natCast_add] at high
    change 2 < (((n:Rat)+1)*δ)*(((n:Rat)+1)*δ) at high
    grind

theorem tolerance {δ : Rat} (positive : 0 < δ) :
    ∃ s : Rat, 0 ≤ s ∧ s*s ≤ 2 ∧ Above (1+2*s/3+δ) := by
  have bound : 2 ≤ ((2*δ.den:Nat):Rat) * δ := by
    rw [Rat.natCast_mul,Rat.mul_assoc]
    change 2 ≤ 2 * ((δ.den:Rat) * δ)
    have := den_lower positive
    grind
  have prod := Rat.mul_le_mul_of_nonneg_left bound (Rat.le_trans (by decide) bound)
  obtain ⟨s,nn,lo,hi⟩ := crossing δ positive (2*δ.den) (by grind)
  have extra := Rat.mul_nonneg nn (Rat.le_of_lt positive)
  have sq := Rat.mul_pos positive positive
  exact ⟨s,nn,lo,by unfold Above;constructor <;> grind⟩

/-- Real numbers represented as open lower Dedekind cuts of the rationals.
`x.below r` means r < x. -/
structure Cut where
  below : Rat → Prop
  nonempty : ∃ x, below x
  proper : ∃ x, ¬ below x
  lower : ∀ {x y}, x < y → below y → below x
  rounded : ∀ {x}, below x → ∃ y, x < y ∧ below y

def Cut.add (x y : Cut) : Cut where
  below r := ∃ a b, x.below a ∧ y.below b ∧ r = a+b
  nonempty := by
    obtain ⟨a,ha⟩ := x.nonempty
    obtain ⟨b,hb⟩ := y.nonempty
    exact ⟨a+b,a,b,ha,hb,rfl⟩
  proper := by
    obtain ⟨a,ha⟩ := x.proper
    obtain ⟨b,hb⟩ := y.proper
    refine ⟨a+b,?_⟩
    rintro ⟨u,v,hu,hv,e⟩
    have h1 : ¬ a < u := fun h => ha (x.lower h hu)
    have h2 : ¬ b < v := fun h => hb (y.lower h hv)
    obtain ⟨w,lt,hw⟩ := x.rounded hu
    have h3 : ¬ a < w := fun h => ha (x.lower h hw)
    grind
  lower := by
    intro r s lt
    rintro ⟨a,b,ha,hb,eq⟩
    exact ⟨r-b,b,x.lower (by grind) ha,hb,by grind⟩
  rounded := by
    intro r
    rintro ⟨a,b,ha,hb,eq⟩
    obtain ⟨c,lt,hc⟩ := x.rounded ha
    exact ⟨c+b,by grind,c,b,hc,hb,rfl⟩

instance : Add Cut := ⟨Cut.add⟩

/-- The open lower cut of 1 + 2√2/3. The branch below 1 keeps the
positive root when using the squared inequality. -/
def limitingFactor : Cut where
  below r := r < 1 ∨ 9*(r-1)*(r-1) < 8
  nonempty := ⟨0,.inl (by decide)⟩
  proper := ⟨2,by decide +kernel⟩
  lower := by
    intro x y lt h
    by_cases l : x < 1
    · exact .inl l
    have sq := Rat.mul_lt_mul_of_pos_right (show x-1 < y-1 by grind) (show 0 < y-1 by grind)
    have sq' := Rat.mul_le_mul_of_nonneg_left (show x-1 ≤ y-1 by grind) (show 0 ≤ x-1 by grind)
    grind
  rounded := by
    intro x h
    by_cases l : x < 1
    · exact ⟨1,l,.inr (by decide +kernel)⟩
    have high : 9*(x-1)*(x-1) < 8 := by grind
    have lo : 0 ≤ x-1 := by grind
    have nn := Rat.mul_nonneg lo lo
    have up : x-1 ≤ 1 := by
      apply Classical.byContradiction
      intro no
      have := Rat.mul_le_mul_of_nonneg_right (show 1 ≤ x-1 by grind) lo
      grind
    let d := (8 - 9*(x-1)*(x-1))/100
    have pos : 0 < d := by unfold d;grind
    have small : d ≤ 1 := by unfold d;grind
    have a := Rat.mul_le_mul_of_nonneg_right up (Rat.le_of_lt pos)
    have b := Rat.mul_le_mul_of_nonneg_right small (Rat.le_of_lt pos)
    have gap : 100*d = 8 - 9*(x-1)*(x-1) := by unfold d;grind
    exact ⟨x+d,by grind,.inr (by grind)⟩

/-- Pick a rational ratio strictly between the limit and the limit
plus any positive real δ. -/
theorem between (δ : Cut) (pos : δ.below 0) :
    ∃ R, Above R ∧ (limitingFactor + δ).below R := by
  obtain ⟨q,hq,mem⟩ := δ.rounded pos
  obtain ⟨s,nn,sq,good⟩ := tolerance (show 0 < q/2 by grind)
  let a := 1+2*s/3-q/2
  refine ⟨_,good,a,q,?_,mem,by unfold a;grind⟩
  by_cases h : a < 1
  · exact .inl h
  have lt : a-1 < 2*s/3 := by unfold a;grind
  have b := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt lt) (show 0 ≤ a-1 by grind)
  have c := Rat.mul_lt_mul_of_pos_right lt (show 0 < 2*s/3 by grind)
  exact .inr (by grind)

end KMST.Accuracy
