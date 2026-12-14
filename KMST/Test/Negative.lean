import KMST.Test.Match

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A negative sweep pays for every larger retained terminal. Accrued
fees per terminal are carried as an induction parameter. -/
namespace KMST.Test
open Growth PrizeFlow

def base : Rat := radixNat
def rate := reward - explicit.xi
def Spaced (xs : List Slot) := xs.Pairwise (fun a b => base * a.high ≤ b.low)
def Due (xs : List Slot) (d : Rat) := ∀ a ∈ xs, d ≤ explicit.xi * a.low

variable {q : Scale} {G : Graph} {a : Slot} {xs : List Slot}
  {r : Nat} {h : Labels} {d : Rat} {us : List Nat}

theorem xi_pos : 0 < explicit.xi := parameters_valid.xiLo
theorem rate_pos : 0 < rate := by
  have := parameters_valid.gamma_gt_one
  have := xi_pos
  unfold Parameters.gamma at *
  unfold rate reward
  grind
theorem base_hi : 1 < base := by unfold base;have := radix_ge;grind

private theorem spare (x b c u v z : Rat) (xp : 0 < x) (pos : 0 < u)
    (budget : x+14*c ≤ x*b) (order : u < v) (sep : b*v ≤ z) :
    x*u + 14*(c*v) ≤ x*z := by
  have less := Rat.mul_le_mul_of_nonneg_left (Rat.le_of_lt order) (Rat.le_of_lt xp)
  have high := Rat.mul_le_mul_of_nonneg_right budget (show 0 ≤ v by grind)
  have more := Rat.mul_le_mul_of_nonneg_left sep (Rat.le_of_lt xp)
  rw [show (x+14*c)*v = x*v + 14*(c*v) by grind,Rat.mul_assoc] at high
  grind

theorem ordered (valid : ∀ a ∈ xs, a.Valid) (spaced : Spaced xs) :
    xs.Pairwise (fun a b => a.high ≤ b.low) := by
  induction xs with
  | nil => exact .nil
  | cons a xs ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp valid
    obtain ⟨gap,order⟩ := List.pairwise_cons.mp spaced
    refine List.pairwise_cons.mpr ⟨?_,ih rest order⟩
    intro b hb
    have pos : 0 ≤ a.high := by have := ok.pos;have := ok.above;grind
    have le := Rat.mul_le_mul_of_nonneg_right (Rat.le_of_lt base_hi) pos
    rw [Rat.one_mul] at le
    exact Rat.le_trans le (gap b hb)

theorem Due.next (due : Due (a :: xs) d) (ok : a.Valid)
    (gap : ∀ b ∈ xs, base*a.high ≤ b.low) (r : Nat) (h : Labels) :
    Due xs (d + penalty (a.scale r h)) := by
  intro b hb
  have space := spare explicit.xi base multiplier a.low a.high b.low xi_pos ok.pos
    (by
      unfold base multiplier
      rw [radix_margin]
      have := resolution_rat
      have := parameters_valid.xiHi
      have := parameters_valid.alphaHi
      grind) ok.above (gap b hb)
  exact Rat.le_trans ((show ∀ a b c : Rat, a ≤ b → a+c ≤ b+c by intros;grind)
    _ _ _ (due a List.mem_cons_self)) space

theorem Due.spend (due : Due (a :: xs) d) (h : Labels)
    (lab : ∀ u ∈ us, a.active h u = true) :
    d * us.length ≤ explicit.xi * total h us := by
  rw [Rat.mul_comm d,← fixed_sum,← total_mul]
  apply sum_le
  intro u hu
  exact Rat.le_trans (due a List.mem_cons_self) (Rat.mul_le_mul_of_nonneg_left
    (Slot.mem.mp (lab _ hu)).1 (Rat.le_of_lt xi_pos))

private theorem fees {a b d x y l n m p u v c w : Rat}
    (r : a = b-d) (sum : x = y+l) (len : n = m+p) (now : c*m ≤ d*y)
    (step : u ≤ v - b*y + w*p) (future : a*l + (c+w)*p ≤ u) :
    a*x + c*n ≤ v := by
  rw [sum,len,show a*(y+l) = a*y+a*l by grind,
    show c*(m+p) = c*m+c*p by grind,show a*y = b*y - d*y by rw [r];grind]
  rw [show (c+w)*p = c*p+w*p by grind] at future
  grind

theorem Clear.bound (valid : ∀ a ∈ xs, a.Valid) (spaced : Spaced xs)
    (due : Due xs d) (clear : Clear r h xs G) (conn : Connected G)
    (hz : h r = 0) {t : Tree} (tree : Builds G t.vertices t.edges)
    (root : r ∈ t.vertices) (nd : us.Nodup) (sub : us ⊆ t.vertices)
    (found : ∀ u ∈ us, Member xs h u) :
    rate * total h us + d * us.length ≤ t.cost := by
  induction xs generalizing d G t us with
  | nil =>
    cases us with
    | cons u us =>
      obtain ⟨a,ha,_⟩ := found _ List.mem_cons_self
      contradiction
    | nil =>
      change rate * 0 + d * (0 : Rat) ≤ _
      rw [Rat.mul_zero,Rat.mul_zero,Rat.add_zero]
      exact total_nonneg (fun e _ => e.nonneg)
  | cons a xs ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp valid
    obtain ⟨gap,order⟩ := List.pairwise_cons.mp spaced
    rw [Clear] at clear
    let now := us.filter (a.active h)
    let future := us.filter (fun u => !a.active h u)
    have split : (now ++ future).Perm us := List.filter_append_perm _ _
    have sum := (total_perm h split).symm.trans (total_append _ _ _)
    have len := congrArg (fun n : Nat => (n : Rat)) split.length_eq.symm
    simp only [List.length_append,Rat.natCast_add] at len
    have f : Failed (a.scale r h) G :=
      ⟨conn,ok.bounded (tree.valid _ root) hz,rejects conn clear.1⟩
    have lab : Labeled (a.scale r h) G now :=
      ⟨nd.sublist List.filter_sublist,fun _ hv =>
        ⟨tree.valid _ (sub (List.mem_filter.mp hv).1),(List.mem_filter.mp hv).2⟩⟩
    obtain ⟨z,join,step⟩ := f.project tree root lab
      (fun _ hv => sub (List.mem_filter.mp hv).1)
      (ys := future) (fun _ hv => sub (List.mem_filter.mp hv).1)
    have later (u : Nat) (hu : u ∈ future) : Member xs h u := by
      obtain ⟨before,no⟩ := List.mem_filter.mp hu
      obtain ⟨b,hb,yes⟩ := found u before
      rcases List.mem_cons.mp hb with rfl|tail
      · simp [yes] at no
      exact ⟨_,tail,yes⟩
    have fee := due.spend h (us := now) (fun _ hv => (lab.mem _ hv).2)
    have next := ih rest order (due.next ok gap r h) clear.2 (change_conn _ conn)
      (t := z) join.1 (join.2 List.mem_cons_self) (nd.sublist List.filter_sublist)
      (fun _ hv => join.2 (List.mem_cons_of_mem _ hv)) later
    exact fees (a := rate) rfl sum len fee step next

def selected (xs : List Slot) (h : Labels) (u : Nat) := xs.any (fun a => a.active h u)

theorem Clear.select (valid : ∀ a ∈ xs, a.Valid) (spaced : Spaced xs)
    (clear : Clear r h xs G) (conn : Connected G)
    (hz : h r = 0) {t : Tree} (tree : Builds G t.vertices t.edges)
    (root : r ∈ t.vertices) :
    rate * total h (t.vertices.filter (selected xs h)) ≤ t.cost := by
  have due : Due xs 0 := fun a ha => Rat.le_of_lt (Rat.mul_pos xi_pos (valid a ha).pos)
  have le := clear.bound valid spaced due conn hz tree root
    (tree.distinct.sublist List.filter_sublist) (fun _ hu => (List.mem_filter.mp hu).1)
    (us := t.vertices.filter (selected xs h))
    (fun _ hu => List.any_eq_true.mp (List.mem_filter.mp hu).2)
  rw [Rat.zero_mul,Rat.add_zero] at le
  exact le

end KMST.Test
