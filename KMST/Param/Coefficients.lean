import KMST.Param.Replay

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Bounds on affine coefficients in a shared integer scale. We allow
a whole batch of charges at every step, including every leader. This
gives a quadratic bit bound without exploiting sparse meter support. -/
namespace KMST.Param
open Search Growth

def Word (D B : Nat) (x : Rat) := ∃ k : Int, x * (D : Rat) = k ∧ k.natAbs ≤ B

structure Fits (D B : Nat) (f : Form) : Prop where
  base : Word D B f.base
  slope : Word D B f.slope

variable {D B C J : Nat} {x y : Rat} {f g : Form}

theorem Word.zero (D B : Nat) : Word D B 0 := ⟨0,by grind, Nat.zero_le _⟩

theorem Word.mono (h : Word D B x) (le : B ≤ C) : Word D C x := by
  obtain ⟨k,hk,small⟩ := h
  exact ⟨k,hk,Nat.le_trans small le⟩

theorem Word.plus (a : Word D B x) (b : Word D C y) : Word D (B+C) (x+y) := by
  obtain ⟨u,hu,su⟩ := a
  obtain ⟨v,hv,sv⟩ := b
  exact ⟨u+v,by rw [Rat.add_mul,hu,hv,Rat.intCast_add],
    Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add su sv)⟩

theorem Word.minus (a : Word D B x) (b : Word D C y) : Word D (B+C) (x-y) := by
  obtain ⟨u,hu,su⟩ := a
  obtain ⟨v,hv,sv⟩ := b
  exact ⟨u-v,by rw [Rat.intCast_sub,← hu,← hv];grind,
    Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add su sv)⟩

theorem Word.widen (a : Word D B x) (n : Nat) : Word (D*n) (B*n) x := by
  obtain ⟨u,hu,su⟩ := a
  refine ⟨u*n,?_,?_⟩
  · rw [Rat.natCast_mul,← Rat.mul_assoc,hu,Rat.intCast_mul,Rat.intCast_natCast]
  · rw [Int.natAbs_mul,Int.natAbs_natCast];exact Nat.mul_le_mul_right _ su

theorem Word.times (a : Word D B x) (n : Nat) : Word D (B*n) (x * (n : Rat)) := by
  obtain ⟨u,hu,su⟩ := a
  refine ⟨u*n,?_,?_⟩
  · rw [Rat.intCast_mul,Rat.intCast_natCast,← hu];grind
  · rw [Int.natAbs_mul,Int.natAbs_natCast];exact Nat.mul_le_mul_right _ su

theorem Word.half (a : Word D B x) : Word (D*2) B (x/2) := by
  obtain ⟨u,hu,su⟩ := a
  exact ⟨u,by rw [Rat.natCast_mul,← hu];grind,su⟩

theorem Word.self (x : Rat) : Word x.den x.num.natAbs x := by
  have eq := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at eq
  have hn := Rat.natCast_pos.mpr x.den_pos
  exact ⟨x.num,(congrArg (· * (x.den : Rat)) eq.symm).trans
    (Rat.div_mul_cancel (by grind)),Nat.le_refl _⟩

theorem Fits.zero (D B : Nat) : Fits D B (.constant 0) := ⟨.zero _ _,.zero _ _⟩
theorem Fits.mono (a : Fits D B f) (le : B ≤ C) : Fits D C f :=
  ⟨a.base.mono le,a.slope.mono le⟩
theorem Fits.plus (a : Fits D B f) (b : Fits D C g) : Fits D (B+C) (f.plus g) :=
  ⟨a.base.plus b.base,a.slope.plus b.slope⟩
theorem Fits.minus (a : Fits D B f) (b : Fits D C g) : Fits D (B+C) (f.minus g) :=
  ⟨a.base.minus b.base,a.slope.minus b.slope⟩
theorem Fits.widen (a : Fits D B f) (n : Nat) : Fits (D*n) (B*n) f :=
  ⟨a.base.widen n,a.slope.widen n⟩
theorem Fits.half (a : Fits D B f) : Fits (D*2) B f.half := ⟨a.base.half,a.slope.half⟩
theorem Fits.times (a : Fits D B f) (n : Nat) : Fits D (B*n) (f.times n) :=
  ⟨a.base.times n,a.slope.times n⟩

theorem Fits.sized (a : Fits D B f) (pos : 0 < D) (cap : B ≤ 2^J) : f.Sized J := by
  obtain ⟨u,hu,_⟩ := a.base
  obtain ⟨v,hv,le⟩ := a.slope
  exact ⟨D,pos,⟨u,hu⟩,v,hv,Nat.le_trans le cap⟩

theorem amount_extend {T : Charges} {q : Test} {d : Form}
    (old : Fits D B (amount T q)) (dt : Fits D C d) (ss : List Site) :
    Fits D (B + C*ss.length) (amount (ss.map (fun s => (s,d)) ++ T) q) := by
  induction ss with
  | nil => simpa using old
  | cons a ss ih =>
    rw [List.map_cons,List.cons_append,amount,List.length_cons,Nat.mul_succ]
    split
    · exact (dt.plus ih).mono (by omega)
    · exact ih.mono (by omega)

def span (n : Nat) := 2^(n+3)

theorem next_room (B n : Nat) : 2*B + 4*B*n ≤ B*span n := by
  have le : 2+4*n ≤ span n := by
    rw [span,Nat.pow_add]
    have := Nat.lt_two_pow_self (n := n)
    omega
  have mul := Nat.mul_le_mul_left B le
  rw [Nat.mul_add,Nat.mul_comm B 2,← Nat.mul_assoc,Nat.mul_comm B 4] at mul
  exact mul

theorem room_large (B n : Nat) : 8*B ≤ B*span n := by
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 3 ≤ n+3 by omega))

theorem bits_bound (M n : Nat) :
    2^M * (span n)^(2*n+1) ≤ 2^(Search.bits M n) := by
  rw [span,← Nat.pow_mul,← Nat.pow_add,Search.bits,Nat.pow_two]
  apply Nat.pow_le_pow_right (by decide)
  have h := Nat.mul_le_mul (show n+3 ≤ 3*(M+n+1) by omega)
    (show 2*n+1 ≤ 2*(M+n+1) by omega)
  have g := Nat.mul_le_mul_right (M+n+1) (show 1 ≤ M+n+1 by omega)
  rw [Nat.one_mul] at g
  rw [Nat.mul_mul_mul_comm] at h
  omega

end KMST.Param
