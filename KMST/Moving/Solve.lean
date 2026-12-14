import KMST.Moving.Bounds
import KMST.Moving.Route

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A single moving parcel. The initial side of the quota is a fixed
bit for the midpoint oracle. The two possible crossing directions use
the same list of candidate trees. -/
namespace KMST.Moving
open Growth Search Purchase Second

def ask (g : Segment) (k startSize : Nat) : Query := fun x =>
  let j := g.atFee x
  (decide (Opposite k startSize (First.size j)),First.work j)

def bracket (g : Segment) (k : Nat) :=
  bisect (ask g k (First.size (g.atFee 0))) (rounds (digitsFor g) g.input.G.n) 0 1

def boundary (g : Segment) (r : Search.Result) := intersect r (system g r.hi)

def pickTree (g : Segment) (k : Nat) :=
  let r := bracket g k
  let z := (boundary g r).1
  Bridge.choose k (route g r.lo r.hi z)

def solve : Solver := fun i ps p k => pickTree ⟨i,ps,[p]⟩ k

variable {g : Segment} {k : Nat}

def Straddles (g : Segment) (k : Nat) :=
  Opposite k (First.size (g.atFee 0)) (First.size (g.atFee 1))

theorem search (conn : Connected g.input.G) (valid : g.input.fixed ⊆ g.input.vertices)
    (gap : Straddles g k) :
    Search.Invariant (ask g k (First.size (g.atFee 0))) (rounds (digitsFor g) g.input.G.n)
      (3*g.input.G.n) 0 1 (bracket g k) := by
  apply (locate _ _ _ _ _ _ _).1
  · intro x _ _
    exact First.run_work (i := g.atFee x) (connected conn _ _ _) valid
  · simp [ask,Opposite]
  · exact decide_eq_true gap

theorem limits (conn : Connected g.input.G) (valid : g.input.fixed ⊆ g.input.vertices)
    (gap : Straddles g k) :
    let r := bracket g k
    let z := (boundary g r).1
    Limit g r.lo z ∧ Limit g r.hi z ∧
      Opposite k (First.size (g.atFee r.lo)) (First.size (g.atFee r.hi)) ∧
      (boundary g r).2 ≤ 2*(2*g.input.G.n*allowance g) := by
  intro r z
  have inv := search conn valid gap
  have hyp (x : Rat) : weak (system g x) x := constraints _ _
  obtain ⟨lo,_,left,right,work⟩ := intersect_spec inv (hyp r.lo) (hyp r.hi)
    (sized g r.lo) (sized g r.hi)
  have nn : 0 ≤ z := Rat.le_trans inv.left lo
  refine ⟨⟨inv.left,nn,left⟩,⟨Rat.le_trans inv.left inv.ordered,nn,right⟩,?_,
    Nat.le_trans work (rows_count _ _)⟩
  have low := inv.low
  have high := inv.high
  simp only [ask,decide_eq_false_iff_not,decide_eq_true_eq,Opposite] at low high
  unfold Opposite r
  omega

theorem pick_spec (conn : Connected g.input.G) (valid : g.input.fixed ⊆ g.input.vertices)
    {tol : Rat} (links : Short g.input tol) (gap : Straddles g k) :
    let t := pickTree g k
    let j := g.atFee (boundary g (bracket g k)).1
    Unordered j.G t ∧ g.input.fixed ⊆ t.vertices ∧ t.vertices.length = k ∧
      SizeCost (First.value j k) tol t.cost := by
  obtain ⟨left,right,both,_⟩ := limits conn valid gap
  have steps := route_spec left right conn valid
  have bound := Purchase.short links g.done g.moving (boundary g (bracket g k)).1
  rcases both with ⟨lo,hi⟩|⟨lo,hi⟩
  · exact steps.choose_spec lo hi bound
  · exact steps.symm.choose_spec lo hi bound

theorem moves : Moves solve := by
  intro i B k ps p conn valid links gap
  let g : Segment := ⟨i,ps,[p]⟩
  have both : Straddles g k := by
    simp only [Straddles,Segment.atFee,start_switch,finish_switch,g]
    exact gap.symm
  exact ⟨_,pick_spec conn valid links both⟩

/-- The approximation statement with both sweeps and the full
edge interpolation algorithm instantiated. Billing parameters remain
explicit to keep correctness independent of cost estimates. -/
theorem approximation {prize : PrizeSolver} {G : Graph} {k : Nat}
    (wins : Wins prize) (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n)
    (initial : Nat) (cost : Driver.Key → Nat) :
    Approx G k ((plan solve prize G k initial cost).answer G k
      (Driver.keys G.n (bits (G.encode k)) Driver.limit)) :=
  Second.approximation moves wins conn pos cap initial cost

end KMST.Moving
