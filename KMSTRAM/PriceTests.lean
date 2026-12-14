import KMSTRAM.Record

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {h : ι → Param.History} {fs : ι → List Form}

theorem Stage.value (r : Stage src x i p t h) (quota : Counter src x k) :
    Fast src x (fun j => form (Param.value (i j) (p j) (k j) (h j))) := by
  let ts j := (h j).trace
  have massRun := r.past.snd.fst.amount r.space (fun j => nonroot (i j)) (by
    let ix (m : Slots ts) := m.1
    have arg := Fast.id (fun m : Slots ts => src m.1)
      (fun m => .pair (x m.1) (siteData (i m.1).G.n (item ts m).1))
    have root := arg.fst.comp (r.input.data.snd.fst.pull ix)
    have cut := arg.snd.testSide (r.input.order.pull ix) root (fun m => (i m.1).validRoot)
    exact cut.neg.congr (by simp [nonroot,ix,ts]))
  have diff := r.input.orderRun.sub quota
  exact massRun.minusForm (r.price.timesForm diff.run diff.bound r.space) r.space

theorem Problem.completed (r : Problem src x i) (price : Fast src x (fun j => form (p j)))
    (sample : Fraction src x t) :
    Stage src x i p t (fun j => (Param.record (i j) (p j) (t j)).out) :=
  ⟨r,price,sample,(r.record price sample).fst⟩

theorem Problem.tests (r : Problem src x i) (price : Fast src x (fun j => form (p j)))
    (cut : Fast src x (fun j => form (u j))) (quota : Counter src x k)
    (sample : Fraction src x t) :
    Fast src x (fun j => row form (Param.tests (i j) (p j) (u j) (k j) (t j))) := by
  have cmp := ((r.completed price sample).value quota).minusForm cut r.space
  have rest := (r.record price sample).snd
  exact Fast.cons (a := fun j => comparison (i j) (p j) (u j) (k j)
    (Param.record (i j) (p j) (t j)).out) cmp rest (rest.len r.space)

theorem Fast.single {α : Type} {e : α → Data} {a : ι → α}
    (r : Fast src x (fun j => e (a j))) : Fast src x (fun j => row e [a j]) :=
  Fast.cons (a := a) r (Fast.nil _ _ e) (Bound.const _ 0)

theorem Fast.formsFor (f : Fast src x (fun j => form (p j))) (sample : Fraction src x t)
    (s : Space src x) : Fast src x (fun j => row form (Search.formsFor (t j) (p j))) := by
  have neg := f.negForm s
  have val := f.eval sample s
  have zero := Decides.priceEq val (.const _ _ 0)
  have pos := Decides.price (.const _ _ 0) val
  have right := Fast.single (a := fun j => (p j).neg) (e := form) neg
  have both := Fast.cons (a := p) f right (Bound.const _ 1)
  have left := Fast.single (a := p) (e := form) f
  refine (zero.branch both (pos.branch left right)).congr ?_
  intro j
  dsimp only [Search.formsFor]
  split <;> first | rfl | split <;> rfl

theorem Fast.rows (l : Fast src x (fun j => row form (fs j))) (sample : Fraction src x t)
    (s : Space src x) : Fast src x (fun j => row form (Search.rows (t j) (fs j))) := by
  have arg := Fast.id (fun m : Slots fs => src m.1) (fun m => .pair (x m.1) (form (item fs m)))
  refine l.flatMap (l.len s) form (fun j => Search.formsFor (t j)) ?_
    (arg.snd.formsFor ((sample.pull (fun m : Slots fs => m.1)).comp arg.fst) (l.slots s))
  refine (Bound.const _ 2).mono ?_
  intro m
  dsimp only [Search.formsFor]
  split
  · simp
  · split <;> simp

def ordinary (i : Input) := (Param.record i (.constant i.price) 0).out

theorem point_self (a : Input) : point a (.constant a.price) 0 = a := by
  simp [point,a.priceNonneg]

theorem ordinary_eq (a : Input) : (ordinary a).eval 0 = run a := by
  have eq := at_sample (p := .constant a.price) (x := 0) a (by simpa using a.priceNonneg)
  rw [point_self] at eq
  exact eq

theorem Fraction.constantForm (q : Fraction src x t) :
    Fast src x (fun j => form (.constant (t j))) := q.run.pair (Fast.fixed _ _ (fraction 0))

theorem Problem.ordinary (r : Problem src x i) :
    Stage src x i (fun j => .constant (i j).price) (fun _ => 0) (fun j => RAM.ordinary (i j)) :=
  r.completed r.price.constantForm (.const _ _ 0)

theorem Problem.value (r : Problem src x i) (quota : Counter src x k) :
    Fraction src x (fun j => First.value (i j) (k j)) := by
  refine ((r.ordinary.value quota).eval (.const _ _ 0) r.space).congr ?_
  intro j
  have eq := sample_value (p := .constant (i j).price) (x := 0)
    (i j) (k j) (by simpa using (i j).priceNonneg)
  rw [point_self] at eq
  exact eq

end KMST.RAM
