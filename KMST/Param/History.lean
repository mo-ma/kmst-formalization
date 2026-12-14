import KMST.Param.Sign
import KMST.First

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Symbolic phase durations. The graph, compulsory order and event
tie-breaking order are fixed. The price is a rational affine form. -/
namespace KMST.Param
open Search Growth

def point (i : Input) (p : Form) (x : Rat) : Input :=
  { i with
    price := if 0 ≤ p.eval x then p.eval x else 0
    priceNonneg := by split <;> grind }

abbrev Charges := List (Site × Form)

def realize (T : Charges) (x : Rat) : Trace := T.map (fun a => (a.1,a.2.eval x))

def amount : Charges → Test → Form
  | [], _ => .constant 0
  | (a,d)::T, q => if q a then d.plus (amount T q) else amount T q

theorem amount_eval (T : Charges) (q : Test) (x : Rat) :
    (amount T q).eval x = mass (realize T x) q := by
  induction T with
  | nil => exact eval_constant _ _
  | cons pair T ih =>
    obtain ⟨a,d⟩ := pair
    change _ = mass ((a,d.eval x)::realize T x) q
    rw [amount,mass_cons]
    cases test : q a <;> simp [ih,Rat.zero_add]

structure Interval where
  label : Nat → Nat
  leaders : List Nat
  duration : Form

def Interval.eval (a : Interval) (x : Rat) : Phase := ⟨a.label,a.leaders,a.duration.eval x⟩

structure History where
  color : Nat → Nat
  trace : Charges
  recorded : List Edge
  phases : List Interval

def start : History := ⟨id,[],[],[]⟩

def History.eval (h : History) (x : Rat) : State :=
  ⟨h.color,realize h.trace x,h.recorded,h.phases.map (fun a => a.eval x)⟩

def sites (h : History) (ls : List Nat) : List Site := ls.map (site (h.eval 0))

def advance (h : History) (ls : List Nat) (a : Resource) (d : Form) : History :=
  ⟨recolor h.color a, (sites h ls).map (fun c => (c,d)) ++ h.trace,
    match a with
    | .edge e => e :: h.recorded
    | .payer _ => h.recorded,
    ⟨h.color,ls,d⟩ :: h.phases⟩

variable {i : Input} {p : Form} {h : History} {x y : Rat}

theorem advance_eval {ls : List Nat} (a : Resource) (d : Form)
    (leadersEq : leaders i (h.eval x) = ls) :
    (advance h ls a d).eval x = step i (h.eval x) ⟨a,d.eval x⟩ := by
  subst ls
  simp only [History.eval,advance,realize,List.map_append,List.map_map,
    Function.comp_def,List.map_cons,step,extend,batch,Interval.eval,sites]
  rfl

def cap (p : Form) : Resource → Form
  | .edge e => .constant e.weight
  | .payer _ => p

def gap (i : Input) (p : Form) (h : History) (a : Resource) :=
  (cap p a).minus (amount h.trace (a.meter i))

def gaps (i : Input) (p : Form) (h : History) := i.resources.map (gap i p h)

theorem gap_eval (hx : 0 ≤ p.eval x) (i : Input) (h : History) (a : Resource) :
    (gap i p h a).eval x = slack (point i p x) (h.eval x).trace a := by
  rw [gap,eval_minus,amount_eval,slack]
  cases a with
  | edge e => rw [cap,eval_constant];rfl
  | payer v =>
    change p.eval x - _ = (if 0 ≤ p.eval x then p.eval x else 0) - _
    rw [if_pos hx];rfl

theorem gap_stable (hs : Stable (gaps i p h) x y) {a : Resource} (ha : a ∈ i.resources) :
    Same ((gap i p h a).eval x) ((gap i p h a).eval y) :=
  hs _ (List.mem_map_of_mem ha)

theorem payer_iff (hx : 0 ≤ p.eval x) (hy : 0 ≤ p.eval y) (hs : Stable (gaps i p h) x y)
    {v : Nat} (hv : v ∈ i.vertices) :
    mass (h.eval x).trace (owner (point i p x) v) < (point i p x).price ↔
    mass (h.eval y).trace (owner (point i p y) v) < (point i p y).price := by
  have he := (gap_stable hs (a := .payer v)
    (List.mem_append_right _ (List.mem_map_of_mem hv))).1
  rw [gap_eval hx,gap_eval hy] at he
  simp only [slack,Resource.cap,Resource.meter,allowance_uniform] at he
  grind

theorem pending_eq (hx : 0 ≤ p.eval x) (hy : 0 ≤ p.eval y) (hs : Stable (gaps i p h) x y) :
    pending (point i p x) (h.eval x) = pending (point i p y) (h.eval y) := by
  apply List.filter_congr
  intro a ha
  change a ∈ i.resources at ha
  cases a with
  | edge e => rfl
  | payer v =>
    have hv : v ∈ i.vertices := by simpa [Input.resources] using ha
    simp only [live,allowance_uniform,payer_iff hx hy hs hv]
    rfl

theorem find_congr {α : Type} {l : List α} {a b : α → Bool}
    (agree : ∀ v ∈ l, a v = b v) : l.find? a = l.find? b := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    obtain ⟨hu,tail⟩ := List.forall_mem_cons.mp agree
    rw [List.find?_cons,List.find?_cons,hu,ih tail]

theorem leaders_eq (hx : 0 ≤ p.eval x) (hy : 0 ≤ p.eval y) (hs : Stable (gaps i p h) x y) :
    leaders (point i p x) (h.eval x) = leaders (point i p y) (h.eval y) := by
  apply List.filter_congr
  intro w _
  apply congrArg (fun a => a == some w)
  apply find_congr
  intro v hv
  change v ∈ priority i at hv
  have mem : v ∈ i.vertices := by
    rcases List.mem_cons.mp hv with rfl | hv
    · exact List.mem_range.mpr i.validRoot
    rcases List.mem_append.mp hv with hv | hv
    · exact (List.mem_filter.mp hv).1
    · exact hv
  have eq : eligible (point i p x) (h.eval x) v = eligible (point i p y) (h.eval y) v := by
    simp only [eligible,allowance_uniform,payer_iff hx hy hs mem]
    rfl
  rw [eq];rfl

end KMST.Param
