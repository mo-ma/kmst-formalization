import KMSTRAM.Boost.Charges
import KMST.Boost.PredictionRun

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false
local instance tuneWeighted : Tuning := numerical

variable {ι κ α : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {t : ι → Rat} {h : ι → Growth.State} {f : ι → Funding}
  {v n : ι → Nat} {xs : ι → List α} {e : α → Data} {a : ι → Resource}
  {b : ι → Alarm} {vs : ι → List Nat}

def prices (f : Funding) (i : Input) := i.vertices.map (allowance (p := f) i)
def ledger (n : Nat) (s : Growth.State) :=
  Data.pair (labels n s.color) (.pair (row (payment n) s.trace)
    (.pair (row edge s.recorded) (row (phase n) s.phases)))

structure Clock (src : ι → List Nat) (x : ι → Data)
    (i : ι → Input) (f : ι → Funding) (h : ι → Growth.State) : Prop where
  input : Problem src x i
  money : Fast src x (fun j => row fraction (prices (f j) (i j)))
  past : Fast src x (fun j => ledger (i j).G.n (h j))

theorem Problem.spent {tr : ι → Trace} (r : Problem src x i)
    (trace : Fast src x (fun j => row (payment (i j).G.n) (tr j)))
    (key : Fast src x (fun j => .atom (v j))) :
    Fraction src x (fun j => mass (tr j) (owner (i j) (v j))) := by
  let ix (m : Slots tr) := m.1
  have arg := Fast.id (fun m : Slots tr => src m.1)
    (fun m => .pair (x m.1) (payment (i m.1).G.n (item tr m)))
  have sub := (r.pull ix).comp arg.fst (trace.dslots r.space)
  exact trace.traceMass r.space (fun j => owner (i j) (v j))
    (sub.owned arg.snd.fst (arg.fst.comp (key.pull ix)))

namespace Clock

theorem space (r : Clock src x i f h) : Space src x := r.input.space

theorem change (r : Clock src x i f h) (ix : κ → ι) {y : κ → Data}
    (prev : Fast (fun l => src (ix l)) y (fun l => x (ix l)))
    (s : Space (fun l => src (ix l)) y) :
    Clock (fun l => src (ix l)) y (fun l => i (ix l)) (fun l => f (ix l))
      (fun l => h (ix l)) :=
  ⟨(r.input.pull ix).comp prev s,prev.comp (r.money.pull ix),prev.comp (r.past.pull ix)⟩

theorem slots (r : Clock src x i f h) (l : Fast src x (fun j => row e (xs j))) :
    Clock (fun j : Slots xs => src j.1) (fun j => .pair (x j.1) (e (item xs j)))
      (fun j => i j.1) (fun j => f j.1) (fun j => h j.1) :=
  r.change (fun j : Slots xs => j.1) (Fast.id _ _).fst (l.slots r.space)

theorem balance (r : Clock src x i f h) (key : Fast src x (fun j => .atom (v j)))
    (valid : ∀ j, v j < (i j).G.n) :
    Fraction src x (fun j => allowance (p := f j) (i j) (v j)) := by
  have hit := r.money.nth key (r.money.len r.space) (by simpa [prices,Input.vertices] using valid)
  exact (hit.congr (by intro j;simp [prices,Input.vertices])).price r.space

theorem budgetTest (r : Clock src x i f h) (key : Fast src x (fun j => .atom (v j)))
    (valid : ∀ j, v j < (i j).G.n) :
    Decides src x (fun j => mass (h j).trace (owner (i j) (v j)) < allowance (p := f j) (i j) (v j)) :=
  Decides.price (r.input.spent r.past.snd.fst key) (r.balance key valid)

theorem eligible (r : Clock src x i f h) (key : Fast src x (fun j => .atom (v j)))
    (valid : ∀ j, v j < (i j).G.n) :
    Decides src x (fun j => Growth.eligible (funding := f j) (i j) (h j) (v j)) := by
  have fixed := r.input.fixed
  have must := Decides.mem key fixed (fixed.len r.space)
  exact (must.or (r.budgetTest key valid)).congr (by simp [Growth.eligible])

theorem leader (r : Clock src x i f h) (key : Fast src x (fun j => .atom (v j))) :
    Fast src x (fun j => optional Data.atom (Growth.leader (funding := f j) (i j)
      (h j) (v j))) := by
  let vs j := priority (i j)
  have list := r.input.priority
  refine list.find (list.len r.space) (fun j u =>
    ((h j).color u == v j) && Growth.eligible (funding := f j) (i j) (h j) u) ?_
  let ix (j : Slots vs) := j.1
  have arg := Fast.id (fun j : Slots vs => src j.1)
    (fun j => .pair (x j.1) (.atom (item vs j)))
  have sub := r.slots list
  have valid (j : Slots vs) : item vs j < (i j.1).G.n := by
    have mem := item_mem vs j
    rcases List.mem_cons.mp mem with eq|mem
    · rw [eq];exact (i j.1).validRoot
    rcases List.mem_append.mp mem with hl|hr
    · exact List.mem_range.mp (List.mem_filter.mp hl).1
    exact List.mem_range.mp hr
  have color := sub.past.fst.labelAt sub.input.order arg.snd valid
  have eq := Decides.eq color (arg.fst.comp (key.pull ix))
  exact (eq.and (sub.eligible arg.snd valid)).congr (by simp [ix,vs])

theorem active (r : Clock src x i f h) :
    Fast src x (fun j => row Data.atom (Growth.leaders (funding := f j) (i j) (h j))) := by
  let vs j := (i j).vertices
  have list := r.input.vertices
  refine list.filter (list.len r.space) (fun j v => Growth.leader
    (funding := f j) (i j) (h j) ((h j).color v) == some v) ?_
  have sub := r.slots list
  have arg := Fast.id (fun j : Slots vs => src j.1) (fun j => .pair (x j.1) (.atom (item vs j)))
  have col := sub.past.fst.labelAt sub.input.order arg.snd (fun j => List.mem_range.mp (item_mem vs j))
  have hit := (sub.leader col).optList
  refine (Decides.mem arg.snd hit (hit.len sub.space)).congr ?_
  intro j
  simp only [vs,beq_iff_eq,Option.mem_toList]

theorem oneSite (r : Clock src x i f h)
    (vRun : Fast src x (fun j => .atom (v j))) (valid : ∀ j, v j < (i j).G.n) :
    Fast src x (fun j => siteData (i j).G.n (site (h j) (v j))) := by
  let vs j := (i j).vertices
  have list := r.input.vertices
  have c := r.past.fst.labelAt r.input.order vRun valid
  refine vRun.pair (list.filter (list.len r.space) (fun j =>
    (site (h j) (v j)).side) ?_)
  let ix (j : Slots vs) := j.1
  have arg := Fast.id (fun j : Slots vs => src j.1) (fun j => .pair (x j.1) (.atom (item vs j)))
  have sub := r.slots list
  have col := sub.past.fst.labelAt sub.input.order arg.snd (fun j => List.mem_range.mp (item_mem vs j))
  exact (Decides.eq col (arg.fst.comp (c.pull ix))).congr
    (by intro j;simp [site,ix,vs])

theorem sites (r : Clock src x i f h) :
    Fast src x (fun j => row (siteData (i j).G.n)
      (Growth.batch (funding := f j) (i j) (h j))) := by
  let ls j := Growth.leaders (funding := f j) (i j) (h j)
  have list := r.active
  refine list.dmap (list.len r.space) (fun j => siteData (i j).G.n)
    (fun j => site (h j)) ?_
  have arg := Fast.id (fun j : Slots ls => src j.1) (fun j => .pair (x j.1) (.atom (item ls j)))
  exact (r.slots list).oneSite arg.snd (fun j => List.mem_range.mp (List.mem_filter.mp (item_mem ls j)).1)

end Clock
end KMST.RAM
