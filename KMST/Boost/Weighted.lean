import KMST.Growth.Upper
import KMST.Growth.Pricing

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable [f : Funding] {i : Input} {T : Trace} {P Q : Tree} {s : Site} {es : List Edge}
    {xs ys : List Nat} {w : Nat}

def missingNodes (i : Input) (xs : List Nat) :=
  i.vertices.filter (fun w => decide (w ∉ xs))

def debt (i : Input) (xs : List Nat) := total (allowance i) (missingNodes i xs)

omit f in
theorem missing_iff : w ∈ missingNodes i xs ↔ w ∈ i.vertices ∧ w ∉ xs := by
  simp [missingNodes]

omit f in
theorem missing_nd (i : Input) (xs : List Nat) : (missingNodes i xs).Nodup :=
  List.nodup_range.sublist List.filter_sublist

theorem debt_nn (i : Input) (xs : List Nat) : 0 ≤ debt i xs :=
  total_nonneg (fun w _ => f.nonneg i w)

theorem debt_anti (i : Input) (sub : xs ⊆ ys) : debt i ys ≤ debt i xs := by
  refine subset_total (missing_nd _ _) (missing_nd _ _) ?_ (fun w _ _ => f.nonneg i w)
  intro v hv
  obtain ⟨mem,out⟩ := missing_iff.mp hv
  exact missing_iff.mpr ⟨mem,fun h => out (sub h)⟩

omit f in
theorem paid_sum (i : Input) (T : Trace) (nd : xs.Nodup) :
    total (fun v => mass T (owner i v)) xs = mass T (assigned i xs) := by
  induction T with
  | nil => exact total_zero (by intro;intros;rfl)
  | cons p T ih =>
    obtain ⟨s,d⟩ := p
    simp only [mass_cons,total_add,paid_once i s d xs nd,ih,assigned]
    rfl

theorem allowance_bound (d : Dual i T) (ok : ∀ v ∈ xs, v ∈ i.vertices ∧ v ∉ i.fixed) :
    mass T (assigned i xs) ≤ total (allowance i) xs := by
  have le : mass T (assigned i xs) ≤ total (fun v => mass T (owner i v)) xs := by
    apply mass_cover d.positive _ (owner i)
    intro x _ hx
    obtain ⟨nr,hv⟩ := Bool.and_eq_true_iff.mp hx
    exact ⟨x.1.owner,of_decide_eq_true hv,Bool.and_eq_true_iff.mpr ⟨nr,by simp⟩⟩
  refine Rat.le_trans le ?_
  clear le
  induction xs with
  | nil => exact Rat.le_refl
  | cons x xs ih =>
    obtain ⟨⟨mem,out⟩,rest⟩ := List.forall_mem_cons.mp ok
    have := d.funds x mem out
    have := ih rest
    rw [total,total]
    grind

theorem omitted (conn : Connected i.G) (fixed : i.fixed ⊆ i.vertices) :
    mass (run i).trace (meets i (pruned i).vertices) + debt i (pruned i).vertices ≤
      mass (run i).trace (nonroot i) := by
  have ok := (prune_spec conn fixed).1
  let us := missingNodes i (pruned i).vertices
  have gone (v : Nat) (hv : v ∈ us) :
      mass (run i).trace (owner i v) = allowance i v ∧
      ∀ x ∈ (run i).trace, x.1.owner = v → (pruned i).vertices.any x.1.side = false := by
    obtain ⟨mem,out⟩ := missing_iff.mp hv
    obtain ⟨c,hc,hit,absent⟩ := ok.omitted v mem out
    obtain ⟨_,paid,inside⟩ := run_paid hc v mem hit
    refine ⟨paid,?_⟩
    intro x hx own
    apply List.any_eq_false.mpr
    intro u hu yes
    have eq := inside _ hx own _ yes
    rw [absent _ hu] at eq
    contradiction
  have bound := charge_exclusion (i := i) (t := (run i).trace) (vs := (pruned i).vertices)
    (run_spec i).1.dual.positive (missing_nd i (pruned i).vertices) (fun x hx hv => (gone _ hv).2 x hx rfl)
  rw [total_congr (g := allowance i) (fun v hv => (gone v hv).1)] at bound
  exact bound

end KMST.Boost.Predicted
