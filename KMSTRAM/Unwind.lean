import KMSTRAM.Counter

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

def laterTests (i : Input) (p : Form) (x : Rat) (j : Nat) :=
  (follow i p x (2*i.G.n-j) (prefixRun i p x j)).tests

theorem later_end (i : Input) (p : Form) (x : Rat) :
    laterTests i p x (2*i.G.n) = [] := by
  rw [laterTests,Nat.sub_self];rfl

theorem unwind (i : Input) (p : Form) (x : Rat) {j : Nat} (lt : j < 2*i.G.n) :
    let prev := prefixRun i p x j
    let here := checks i p x prev
    (if (winner i p x prev).isSome then here ++ laterTests i p x (j+1) else here) =
      laterTests i p x j := by
  dsimp only [laterTests]
  conv => rhs;rw [show 2*i.G.n-j=2*i.G.n-(j+1)+1 by omega,follow]
  rw [prefix_succ,Stage.update]
  cases winner i p x (prefixRun i p x j) <;> rfl

variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {i : ι → Input} {p : ι → Form} {t : ι → Rat} {h : ι → Param.History}

abbrev Rounds (i : ι → Input) := Steps (fun j => 2*(i j).G.n)
def visited (i : ι → Input) (p : ι → Form) (t : ι → Rat) (l : Rounds i) :=
  prefixRun (i l.1) (p l.1) (t l.1) l.2.val

def before (x : ι → Data) (i : ι → Input) (p : ι → Form) (t : ι → Rat) (l : Rounds i) :=
  Data.pair (x l.1) (history (i l.1).G.n (visited i p t l))

theorem Problem.limit (r : Problem src x i) :
    Counter src x (fun j => 2*(i j).G.n) := (Counter.const _ _ 2).mul r.orderRun

theorem Problem.events (r : Problem src x i) : Bound src (fun j => perEvent (i j)) := by
  have len := r.resources.len r.space
  exact len.add (len.pow 2)

theorem Problem.stage (r : Problem src x i) (price : Fast src x (fun j => form (p j)))
    (sample : Fraction src x t) : Stage (fun l : Rounds i => src l.1) (before x i p t)
      (fun l => i l.1) (fun l => p l.1) (fun l => t l.1) (visited i p t) := by
  let ix (l : Rounds i) := l.1
  have arg := Fast.id (fun l : Rounds i => src l.1) (before x i p t)
  have prec := r.precision price (q := fun _ => .constant 0)
    (Fast.fixed _ _ (form (.constant 0)))
  have ct : Bound (fun l : Rounds i => src l.1) (fun l => l.2.val) :=
    (r.limit.bound.pull ix).mono (fun l => Nat.le_of_lt l.2.isLt)
  have g := r.data.fst.bounds r.space r.order
  have s : Space (fun l : Rounds i => src l.1) (before x i p t) :=
    (r.space.pull ix).extend (Foot.history (i := fun l : Rounds i => i l.1)
      (h := visited i p t) (g.pull ix) ct ((prec.bits r.orderRun).bound.pull ix)
      (fun l => prefix_size _ _ _ _ (Nat.le_of_lt l.2.isLt)))
  exact ⟨(r.pull ix).comp arg.fst s,arg.fst.comp (price.pull ix),
    (sample.pull ix).comp arg.fst,arg.snd⟩

end KMST.RAM
