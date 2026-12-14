import KMSTRAM.Raise

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {B : ι → Rat} {r : ι → Search.Result}

theorem Decides.le (a : Fast src x (fun j => .atom (n j))) (b : Fast src x (fun j => .atom (k j))) :
    Decides src x (fun j => n j ≤ k j) :=
  (Decides.lt b a).neg.congr (by simp)

theorem Fraction.upper (a : Fraction src x B) :
    Fraction src x (fun j => First.upper (B j)) := (const _ _ (4 * (1 + explicit.eta))).mul a

theorem Fraction.threshold (a : Fraction src x B) :
    Fraction src x (fun j => KMST.threshold explicit (B j)) := (const _ _ (1 - explicit.d)).mul a

theorem Fraction.priceLine (a : Fraction src x B) :
    Fast src x (fun j => form (First.priceLine (B j))) :=
  (Fast.fixed _ _ (fraction 0)).pair a.upper.run

theorem Problem.point (r : Problem src x i) (price : Fast src x (fun j => form (p j)))
    (sample : Fraction src x t) : Problem src x (fun j => Param.point (i j) (p j) (t j)) :=
  ⟨r.data.fst.pair (r.data.snd.fst.pair (r.data.snd.snd.fst.pair
    (r.completed price sample).evaluated.run)),r.order,r.space⟩

theorem Problem.atPrice (r : Problem src x i) (a : Fraction src x t) :
    Problem src x (fun j => First.atPrice (i j) (t j)) := by
  have eq (j : ι) : Param.point (i j) (.constant (t j)) 0 = First.atPrice (i j) (t j) := by
    simp only [Param.point,eval_constant,First.atPrice]
    split <;> simp_all [reprice]
  rw [← funext eq]
  exact r.point a.constantForm (.const _ _ 0)

theorem Problem.query (r : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (a : Fraction src x B) (quota : Counter src x k) (sample : Fraction src x t) :
    Decides src x (fun j => (First.query (i j) (B j) (k j) (t j)).1) := by
  have pt := r.atPrice (sample.mul a.upper)
  have ok (j : ι) : (First.atPrice (i j) (t j * First.upper (B j))).fixed ⊆
      (First.atPrice (i j) (t j * First.upper (B j))).vertices := by
    rw [First.fixed_eq,Input.vertices,First.graph_eq]
    exact valid j
  have good := Decides.le quota.run (pt.pruned ok).fst.length
  have high := Decides.priceLE a.threshold (pt.value quota)
  exact (good.or high).congr (by simp [First.query,First.size])

def firstBracket (a : Input) (b : Rat) (d : Nat) :=
  bisect (First.query a b d) (rounds (First.digitsFor a b) a.G.n) 0 1

theorem Problem.firstBracket (r : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (a : Fraction src x B) (quota : Counter src x k) :
    Fast src x (fun j => bracket (RAM.firstBracket (i j) (B j) (k j))) := by
  let count j := rounds (First.digitsFor (i j) (B j)) (i j).G.n
  let ix (m : Steps count) := m.1
  let q j := First.query (i j) (B j) (k j)
  have c := (r.precision a.priceLine a.threshold.constantForm).rounds r.orderRun
  refine c.bisect r.space q ?_
  intro s mid
  have arg := Fast.id (fun m : Steps count => src m.1) (trialEnv x q)
  exact ((r.pull ix).comp arg.fst s).query (fun m => valid m.1)
    ((a.pull ix).comp arg.fst) ((quota.pull ix).comp arg.fst) mid

theorem Problem.resolve (h : Problem src x i) (a : Fraction src x B)
    (quota : Counter src x k) (b : Fast src x (fun j => bracket (r j))) :
    Fraction src x (fun j => (First.resolve (i j) (B j) (k j) (r j)).1) := by
  have sample := b.snd.price h.space
  have fs := h.tests a.priceLine a.threshold.constantForm quota sample
  exact b.intersect (fs.rows sample h.space) h.space

end KMST.RAM
