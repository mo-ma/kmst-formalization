import KMST.Boost.Degree

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable {X : List Nat} {a b c : Nat → Nat} {u v w : Nat}
    {S R : State} {i : Input}

variable [f : Funding] {p : Nat} {P : Tree} {ev : Alarm} {t : Tree}

theorem limb_degree (conn : Connected i.G) (tree : Trimmed i a p t)
    (hist : ∀ z ∈ (run i).phases, Compatible P.vertices z.label a)
    (ok : Invariant i S) (hp : current i S ev ∈ (run i).phases) (dt : 0 < ev.time) :
    degreeRate (batch i S) t.edges ≤ 2 * rate (batch i S) (ticket P a p) := by
  have sum := subset_total (f := corrected t S p) (ids_distinct i S)
    (show i.vertices.Nodup from List.nodup_range) (ids_valid ok) (fun x _ no => corrected_idle conn tree hp dt x no)
  rw [corrected_sum tree ok] at sum
  have le (xs : List Nat) :
      degreeRate (xs.map (site S)) t.edges ≤
        total (corrected t S p) (xs.map S.color) + 2 * rate (xs.map (site S)) (ticket P a p) := by
    induction xs with
    | nil => simp only [degreeRate,total,List.map_nil,rate];grind
    | cons v xs ih =>
      have d := point_degree tree (hist _ hp) v (limb_joined conn tree hp _)
      simp only [degreeRate,rate,List.map_cons,total,bit] at d ih ⊢
      grind
  have bound : degreeRate (batch i S) t.edges ≤
      total (corrected t S p) (activeIds i S) + 2 * rate (batch i S) (ticket P a p) :=
    le (leaders i S)
  grind

theorem limb_cost (conn : Connected i.G) (tree : Trimmed i a p t)
    (hist : ∀ z ∈ (run i).phases, Compatible P.vertices z.label a) :
    t.cost ≤ 2 * mass (run i).trace (ticket P a p) := by
  let es := t.edges
  let Q := ticket P a p
  have stepBound (s : State) (ok : Invariant i s) (b : Alarm) (ev : next i s = some b)
      (hp : current i s b ∈ (run i).phases)
      (le : fullLoad s.trace es ≤ 2 * mass s.trace Q) :
      fullLoad (step i s b).trace es ≤ 2 * mass (step i s b).trace Q := by
    have dt := (event_spec ok.dual ev).2.1
    simp only [step,fullLoad_extend,mass_extend]
    by_cases zero : b.time = 0
    · rw [zero];grind
    have pos : 0 < b.time := by grind
    have degree : degreeRate (batch i s) es ≤ 2 * rate (batch i s) Q :=
      limb_degree conn tree hist ok hp pos
    have := Rat.mul_le_mul_of_nonneg_left degree dt
    grind
  have loop (n : Nat) (s : State) (ok : Invariant i s) (fin : iterate i n s = run i)
      (le : fullLoad s.trace es ≤ 2 * mass s.trace Q) :
      fullLoad (run i).trace es ≤ 2 * mass (run i).trace Q := by
    induction n generalizing s with
    | zero => rw [← fin]; exact le
    | succ n ih =>
      rw [iterate] at fin
      cases ev : next i s with
      | none => rw [ev] at fin;rw [← fin];exact le
      | some b =>
        rw [ev] at fin
        have hp : current i s b ∈ (run i).phases := by
          rw [← fin]
          exact phases_mono i n (step i s b) List.mem_cons_self
        exact ih _ (ok.stepInv ev) fin (stepBound s ok b ev hp le)
  have tight : ∀ e ∈ es, mass (run i).trace (crosses e) = e.weight := by
    intro e he
    exact ((run_spec i).1.tight e ((tree.edges.trans List.filter_sublist).subset he)).2.2
  have start : fullLoad initial.trace es ≤ 2 * mass initial.trace Q := by
    rw [fullLoad,initial,load_nil]; simp only [mass,total];grind
  have le := loop _ initial (inv_start i) rfl start
  rw [fullLoad_eq tight] at le
  exact le

end KMST.Boost.Predicted
