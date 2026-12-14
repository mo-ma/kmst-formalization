import KMST.Boost.Window

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {U : Rat} {j : Input} {v : Rat}

def attempt (i : Input) (ps : List Parcel) (B U : Rat) (k : Nat) : Sweep.Result :=
  if gain i ps < excess i k B then .violation 0
  else if k ≤ size (enabled i ps) then .answer (single i k ps)
  else Sweep.travel i ps B U k

theorem Opening.attempt (o : Opening i B k) (safe : Safe i B ps) (owned : Owned i ps)
    (le : i.price ≤ U) :
    Sweep.Spec i ps B U k (Boost.attempt i ps B U k) := by
  have eq : excess i k B = 0 := by unfold excess;rw [o.paid,Rat.sub_self]
  rw [Boost.attempt]
  split
  · next bad =>
    rw [Sweep.Spec,Sweep.atZero]
    have neg : gain i ps/unitCost B < 0 := (Rat.div_lt_iff o.unit).mpr (by grind)
    rw [o.toSetup.identity] at neg
    have z : X i k B = 0 := by rw [X,eq,Rat.div_def,Rat.zero_mul]
    exact ⟨Rat.le_refl,by decide,by rw [z];exact Rat.le_refl,by grind⟩
  · next ok =>
    split
    · next big => exact o.single safe owned (by grind) (by grind) (.inl ⟨o.small,big⟩)
    · next small =>
      apply Sweep.travel_spec o.toSetup safe owned le
      rw [start,if_pos (by rw [o.paid];exact Rat.le_refl)]
      omega

def tryTree (i : Input) (k : Nat) (B : Rat) (t : Tree) : Tree ⊕ Input :=
  match attempt i (pieces i B t) B (upper B) k with
  | .answer out => .inl out
  | .violation z => .inr (Sweep.atTime i (upper B) z)
  | .short => .inr i

structure Over (i j : Input) (k : Nat) (B : Rat) (t : Tree) : Prop where
  later : Later i j (relative i j)
  high : 0 ≤ X j k B
  bad : a < F j k B (pieces j B t) + bill B (pieces i B t)

theorem Opening.tryTree (o : Opening i B k) (tree : Builds i.G t.vertices t.edges) :
    match Boost.tryTree i k B t with
    | .inl out => Output i B k out
    | .inr j => Over i j k B t := by
  have ans := o.attempt (o.safe tree) (pieces_owned tree o.short o.hpos) o.high
  rw [Boost.tryTree]
  cases eq : Boost.attempt i (pieces i B t) B (upper B) k with
  | answer out => rw [eq] at ans;exact ans
  | violation z =>
    rw [eq,Sweep.Spec] at ans
    obtain ⟨lo,hi,xp,bad⟩ := ans
    have later := o.window o.high lo hi
    exact ⟨later,xp,by rw [later.parts];exact bad⟩
  | short =>
    rw [eq,Sweep.Spec] at ans
    exact False.elim (Nat.not_lt_of_ge (o.end_high _) ans)

def partialSearch (i : Input) (k : Nat) (B v : Rat) (t : Tree) : Option Tree :=
  match attempt i (pieces i B t) B ((1+v)*i.price) k with
  | .answer out => some out
  | _ => none

theorem Opening.partialSearch (o : Opening i B k) (tree : Builds i.G t.vertices t.edges)
    (nn : 0 ≤ v)
    (paid : ∀ j u, Later i j u → u ≤ v → F j k B (pieces j B t)+bill B (pieces i B t) ≤ a) :
    match Boost.partialSearch i k B v t with
    | some out => Output i B k out
    | none => size (start (raised i v) k B (pieces (raised i v) B t)) < k := by
  have le := price_up i nn
  have ans := o.attempt (o.safe tree) (pieces_owned tree o.short o.hpos) le
  rw [Boost.partialSearch]
  cases eq : Boost.attempt i (pieces i B t) B ((1+v)*i.price) k with
  | answer out => rw [eq] at ans;exact ans
  | short =>
    rw [eq,Sweep.Spec] at ans
    simp only
    rw [(raised_later i nn).parts]
    exact ans
  | violation z =>
    rw [eq,Sweep.Spec] at ans
    obtain ⟨lo,hi,_,bad⟩ := ans
    have later := o.window le lo hi
    have bound := (Sweep.interval le lo hi).2
    have uv : relative i (Sweep.atTime i ((1+v)*i.price) z) ≤ v :=
      Rat.le_of_mul_le_mul_right (by have := later.price;grind) o.low
    have p := paid _ _ later uv
    rw [later.parts] at p
    exact False.elim (by grind)

end KMST.Boost
