import KMST.Boost.Hierarchy

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

variable {f g : Nat → Bool} {q : Site} {d : Rat} {ws : List Nat}

def reward (i : Input) (vs : List Nat) :=
  mass (run i).trace (assigned i (outside i vs))

def profit (i j : Input) (v : Rat) (T : Trace) (vs : List Nat) :=
  (1+tilt v)*reward i vs - mass T (discount j vs)

theorem reward_split (i : Input) (f : Nat → Bool) (vs : List Nat) :
    reward i vs = reward i (vs.filter f) + reward i (vs.filter fun w => !f w) := by
  have eq := mass_split (run i).trace (fun s => f s.owner) (assigned i (outside i vs))
  have same (g : Nat → Bool) :
      (fun s => g s.owner && assigned i (outside i vs) s) =
        assigned i (outside i (vs.filter g)) := by
    funext s
    rw [Bool.eq_iff_iff];simp [assigned,outside]
    grind
  unfold reward
  rw [← same,← same]
  exact eq.symm

theorem discount_split (j : Input) (vs : List Nat)
    (stable : ∀ u w, q.side u = true → q.side w = true → f u = f w) :
    discount j (vs.filter f) q = (f q.owner && discount j vs q) := by
  rw [Bool.eq_iff_iff]
  constructor
  · intro h
    have sub : vs.filter f ⊆ vs := List.filter_sublist.subset
    have inc := discount_sub j sub h
    obtain ⟨w,mem,hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp h).2
    exact Bool.and_eq_true_iff.mpr
      ⟨(stable _ _ q.own hit).trans (List.mem_filter.mp mem).2,inc⟩
  · intro h
    obtain ⟨yes,dsc⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨no,hit⟩ := Bool.and_eq_true_iff.mp dsc
    obtain ⟨w,mem,hit⟩ := List.any_eq_true.mp hit
    exact Bool.and_eq_true_iff.mpr ⟨no,List.any_eq_true.mpr
      ⟨w,List.mem_filter.mpr ⟨mem,(stable _ _ hit q.own).trans yes⟩,hit⟩⟩

theorem discount_partition (j : Input) (vs : List Nat) (stable : Stable T f) :
    mass T (discount j vs) = mass T (discount j (vs.filter f)) +
      mass T (discount j (vs.filter fun w => !f w)) := by
  induction T with
  | nil => simp only [mass,total];grind
  | cons x T ih =>
    obtain ⟨q,d⟩ := x
    have st := stable (q,d) List.mem_cons_self
    have neg := stable.not (q,d) List.mem_cons_self
    have rest := ih (fun a ha => stable a (List.mem_cons_of_mem _ ha))
    rw [mass_cons,mass_cons,mass_cons,discount_split j vs st,discount_split j vs neg]
    cases f q.owner <;> simp <;> grind

theorem profit_split (i j : Input) (v : Rat) (vs : List Nat) (stable : Stable T f) :
    profit i j v T vs = profit i j v T (vs.filter f) +
      profit i j v T (vs.filter fun w => !f w) := by
  unfold profit
  rw [reward_split i f vs,discount_partition j vs stable]
  grind

theorem profit_nil (i j : Input) (v : Rat) (T : Trace) : profit i j v T [] = 0 := by
  have a (t : Trace) : mass t (assigned i (outside i [])) = 0 := by
    apply total_zero;intro x _;simp [term,assigned,outside]
  have b : mass T (discount j []) = 0 := by
    apply total_zero;intro x _;simp [term,discount]
  rw [profit,reward,a,b,Rat.mul_zero,Rat.sub_self]

theorem profit_step (i j : Input) (v : Rat) (T : Trace) (vs : List Nat) (q : Site) (d : Rat) :
    profit i j v ((q,d)::T) vs =
      profit i j v T vs - (if discount j vs q then d else 0) := by
  unfold profit
  rw [mass_cons];grind

end KMST.Boost
