import KMST.Growth.Rates
import KMST.Metric.Expansion

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Integer scaling for the ordinary clock. All charge durations share
a denominator obtained by doubling a common input denominator at most
once per event. This bounds the denominator without reducing fractions. -/
namespace KMST

def Scaled (D : Nat) (x : Rat) : Prop := ∃ z : Int, x * (D : Rat) = z

namespace Scaled
variable {D : Nat} {x y : Rat}

theorem zero (D : Nat) : Scaled D 0 := ⟨0,by grind⟩

theorem self (x : Rat) : Scaled x.den x := by
  have eq := Rat.num_divInt_den x
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at eq
  refine ⟨x.num,?_⟩
  have hn := Rat.natCast_pos.mpr x.den_pos
  exact (congrArg (· * (x.den : Rat)) eq.symm).trans (Rat.div_mul_cancel (by grind))

theorem extend (h : Scaled D x) (n : Nat) : Scaled (D*n) x := by
  obtain ⟨z,eq⟩ := h
  exact ⟨z*n,by rw [Rat.natCast_mul,← Rat.mul_assoc,eq,Rat.intCast_mul,Rat.intCast_natCast]⟩

theorem add (a : Scaled D x) (b : Scaled D y) : Scaled D (x+y) := by
  obtain ⟨u,h⟩ := a
  obtain ⟨v,k⟩ := b
  exact ⟨u+v,by rw [Rat.add_mul,h,k,Rat.intCast_add]⟩

theorem sub (a : Scaled D x) (b : Scaled D y) : Scaled D (x-y) := by
  obtain ⟨u,h⟩ := a
  obtain ⟨v,k⟩ := b
  exact ⟨u-v,by rw [Rat.intCast_sub,← h,← k];grind⟩

theorem half (h : Scaled D (2*x)) : Scaled (D*2) x := by
  obtain ⟨z,eq⟩ := h
  refine ⟨z,?_⟩
  rw [Rat.natCast_mul]
  grind

theorem mul_nat (h : Scaled D x) (n : Nat) : Scaled D (x * (n : Rat)) := by
  obtain ⟨z,eq⟩ := h
  refine ⟨z*n,?_⟩
  rw [Rat.intCast_mul,Rat.intCast_natCast,← eq]
  grind

theorem sum {α : Type} {f : α → Rat} {xs : List α} (ok : ∀ x ∈ xs, Scaled D (f x)) :
    Scaled D (total f xs) := by
  induction xs with
  | nil => exact zero _
  | cons a xs ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp ok
    exact h.add (ih t)

end Scaled

def denominator : List Edge → Nat
  | [] => 1
  | e :: es => e.weight.den * denominator es

theorem denominator_pos (es : List Edge) : 0 < denominator es := by
  induction es with
  | nil => exact Nat.zero_lt_one
  | cons e es ih => exact Nat.mul_pos e.weight.den_pos ih

theorem denominator_bits (es : List Edge) :
    denominator es ≤ 2 ^ bits (es.flatMap Edge.encode) := by
  induction es with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    have le := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_log2_self (n := e.weight.den))) ih
    rw [← Nat.pow_add] at le
    refine Nat.le_trans le (Nat.pow_le_pow_right (by decide) ?_)
    simp only [List.flatMap_cons,Edge.encode,List.cons_append,List.nil_append,bits]
    omega

theorem denominator_input (G : Graph) (k : Nat) :
    denominator G.edges ≤ 2 ^ bits (G.encode k) := by
  apply Nat.le_trans (denominator_bits _)
  apply Nat.pow_le_pow_right (by decide)
  simp only [Graph.encode,bits]; omega

theorem denominator_edge {e : Edge} {es : List Edge} (he : e ∈ es) :
    Scaled (denominator es) e.weight := by
  induction es with
  | nil => contradiction
  | cons f fs ih =>
    rw [denominator]
    rcases List.mem_cons.mp he with rfl | h
    · exact (Scaled.self _).extend _
    · rw [Nat.mul_comm]; exact (ih h).extend _

theorem denominator_oriented {e : Edge} {G : Graph} (he : e ∈ G.oriented) :
    Scaled (denominator G.edges) e.weight := by
  rcases List.mem_append.mp he with h | h
  · exact denominator_edge h
  · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact denominator_edge (e := f) hf

theorem denominator_metric {G : Graph} {R : List Nat} (conn : Connected G)
    (reg : Metric.Region G R) {e : Edge} (he : e ∈ (Metric.closure G R).oriented) :
    Scaled (denominator G.edges) e.weight := by
  obtain ⟨w,_,eq⟩ := Metric.paths_spec conn reg he
  rw [← eq]
  exact Scaled.sum (fun _ h => denominator_oriented (w.input h))

namespace Growth

def OnGrid (D : Nat) (t : Trace) := ∀ x ∈ t, Scaled D x.2
def Costs (D : Nat) (i : Input) :=
  Scaled D i.price ∧ ∀ e ∈ i.G.edges, Scaled D e.weight

variable {D : Nat} {i : Input} {s : State} {b : Alarm} {t : Trace}

theorem OnGrid.mass (onGrid : OnGrid D t) (p : Test) : Scaled D (Growth.mass t p) := by
  apply Scaled.sum
  intro x hx
  unfold term;split
  · exact onGrid x hx
  · exact Scaled.zero _

theorem OnGrid.extend (onGrid : OnGrid D t) (n : Nat) : OnGrid (D*n) t :=
  fun x h => (onGrid x h).extend n

theorem Costs.extend (cost : Costs D i) (n : Nat) : Costs (D*n) i :=
  ⟨cost.1.extend _,fun _ h => (cost.2 _ h).extend _⟩

theorem time_grid (cost : Costs D i) (ok : Invariant i s) (grid : OnGrid D s.trace)
    (ev : next i s = some b) : Scaled (D*2) b.time := by
  have cap : Scaled D (b.item.cap i) := by
    have pending := (event_spec ok.dual ev).1
    cases eq : b.item with
    | edge e =>
      rw [eq] at pending
      exact cost.2 e (pending_info pending).1
    | payer => exact cost.1
  have sl : Scaled D (slack i s.trace b.item) := cap.sub (grid.mass _)
  rcases increment ok ev with zero | one | two
  · rw [zero];exact Scaled.zero _
  · rw [one];exact sl.extend _
  · apply Scaled.half;rw [two];exact sl

theorem step_grid (cost : Costs D i) (ok : Invariant i s) (grid : OnGrid D s.trace)
    (ev : next i s = some b) : OnGrid (D*2) (step i s b).trace := by
  intro x hx
  rcases List.mem_append.mp hx with now | old
  · obtain ⟨a,_,rfl⟩ := List.mem_map.mp now
    exact time_grid cost ok grid ev
  · exact (grid _ old).extend _

theorem run_grid (cost : Costs D i) :
    OnGrid (D * 2^(2*i.G.n)) (run i).trace := by
  have loop (n : Nat) (s : State) (d : Nat) (cs : Costs d i)
      (ok : Invariant i s) (grid : OnGrid d s.trace) :
      OnGrid (d*2^n) (iterate i n s).trace := by
    induction n generalizing s d with
    | zero => simpa only [Nat.pow_zero,Nat.mul_one,iterate] using grid
    | succ n ih =>
      rw [iterate]
      cases ev : next i s with
      | none => exact grid.extend _
      | some b =>
        rw [Nat.pow_succ,Nat.mul_comm _ 2,← Nat.mul_assoc]
        exact ih _ _ (cs.extend 2) (ok.stepInv ev) (step_grid cs ok grid ev)
  exact loop _ initial D cost (inv_start i) (by intro _ h;contradiction)

theorem lower_grid (cost : Costs D i) (k : Nat) :
    Scaled (D * 2^(2*i.G.n)) (lower i (run i).trace k) :=
  ((run_grid cost).mass _).sub ((cost.1.extend _).mul_nat _)

theorem grid_bound (i : Input) (k : Nat) :
    ∃ d : Nat, 0 < d ∧ d ≤ 2^(bits (i.G.encode k) + i.price.den.log2 + 1 + 2*i.G.n) ∧
      OnGrid d (run i).trace ∧ Scaled d (lower i (run i).trace k) := by
  have cost : Costs (denominator i.G.edges * i.price.den) i := by
    constructor
    · rw [Nat.mul_comm];exact (Scaled.self _).extend _
    · exact fun _ he => (denominator_edge he).extend _
  refine ⟨_,Nat.mul_pos (Nat.mul_pos (denominator_pos _) i.price.den_pos)
    (Nat.pow_pos (by decide)),?_,run_grid cost,lower_grid cost k⟩
  rw [Nat.pow_add,Nat.add_assoc (bits _),Nat.pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (denominator_input _ _)
    (Nat.le_of_lt Nat.lt_log2_self))

end Growth
end KMST
