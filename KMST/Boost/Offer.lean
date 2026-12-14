import KMST.Boost.Attempt

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

def funds (i : Input) (B : Rat) (vs : List Nat) :=
  mass (run i).trace (assigned i vs) / unitCost B

def reserve (i : Input) (B : Rat) := funds i B i.fixed

def outside (i : Input) (vs : List Nat) := vs.filter (fun v => decide (v ∉ i.fixed))

def quote (i : Input) (B : Rat) (t : Tree) : Offer Tree :=
  ⟨t, funds i B (outside i t.vertices), bill B (pieces i B t)⟩

def Eligible (i : Input) (B : Rat) (t : Tree) :=
  Range (quote i B t).credit (weight (reserve i B))

theorem div_nn {x y : Rat} (pos : 0 < y) (nn : 0 ≤ x) : 0 ≤ x/y := by
  apply Rat.le_of_mul_le_mul_right _ pos
  rw [Rat.zero_mul,Rat.div_mul_cancel (by grind)]
  exact nn

theorem Setup.funds_nn (h : Setup i B k) (vs : List Nat) : 0 ≤ funds i B vs :=
  div_nn h.unit (mass_nonneg (run_spec i).1.dual.positive _)

theorem Setup.reserve_nn (h : Setup i B k) : 0 ≤ reserve i B := h.funds_nn _

theorem Setup.weight_nn (h : Setup i B k) : 0 ≤ weight (reserve i B) :=
  Rat.mul_nonneg (by decide +kernel : (0:Rat) ≤ 965/1000) h.reserve_nn

/-- The later input has the price of the failed search or the exchange.
A prediction generates the helper trees for I and its filtered subset. -/
abbrev Predict := Input → Input → Rat → Tree → List Tree
abbrev Propose := Input → Rat → Tree

def helpers (i : Input) (k : Nat) (B : Rat) : List Tree → Option Tree
  | [] => none
  | t::ts =>
    match tryTree i k B t with
    | .inl out => some out
    | .inr _ => helpers i k B ts

def Lost (i : Input) (k : Nat) (B : Rat) (ts : List Tree) :=
  ∀ t ∈ ts, ∃ j, Over i j k B t

theorem helpers_spec {ts : List Tree} (o : Opening i B k)
    (ok : ∀ t ∈ ts, Builds i.G t.vertices t.edges) :
    match helpers i k B ts with
    | some out => Output i B k out
    | none => Lost i k B ts := by
  induction ts with
  | nil => intro t ht;cases ht
  | cons t ts ih =>
    obtain ⟨tree,rest⟩ := List.forall_mem_cons.mp ok
    have ans := o.tryTree tree
    rw [helpers]
    cases eq : tryTree i k B t with
    | inl out => rw [eq] at ans;exact ans
    | inr j =>
      rw [eq] at ans
      have tail := ih rest
      simp only
      cases r : helpers i k B ts with
      | some out => rw [r] at tail;exact tail
      | none =>
        rw [r] at tail
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact ⟨j,ans⟩
        · exact tail y hy

end KMST.Boost
