import KMSTRAM.Trial

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {a b : ι → Tree} {v : ι → Nat} {cs ds hs : ι → List Site} {c : ι → Site}
  {z vs : ι → List Nat} {g : ι → Closure.Gap} {gs : ι → List Closure.Gap}

open Closure

open Closure.Gap
variable {ls : ι → List Nat} {w r : ι → Nat} {tr : ι → Trial} {f : ι → Edge}

theorem Fast.twoTrials (key : Fast src x (fun j => .atom (v j))) (ed : Fast src x (fun j => edge (f j))) :
    Fast src x (fun j => row trialData [⟨v j,f j,(f j).u,(f j).v⟩,⟨v j,f j,(f j).v,(f j).u⟩]) := by
  have last := Fast.single (e := trialData) (a := fun j => Trial.mk (v j) (f j) (f j).v (f j).u)
    (key.pair (ed.pair (ed.snd.fst.pair ed.fst)))
  exact Fast.cons (a := fun j => Trial.mk (v j) (f j) (f j).u (f j).v)
    (key.pair (ed.pair (ed.fst.pair ed.snd.fst))) last (Bound.const _ 1)

theorem GapTask.trials (h : GapTask src x n g) :
    Fast src x (fun j => row trialData (g j).trials) := by
  let ys j := (g j).F.vertices
  let ix (m : Slots ys) := m.1
  let es (m : Slots ys) := (g m.1).F.edges
  have arg := Fast.id (fun m : Slots ys => src m.1) (fun m => .pair (x m.1) (.atom (item ys m)))
  have edges := arg.fst.comp (h.data.fst.snd.pull ix)
  have sub := Fast.id (fun u : Slots es => src u.1.1)
    (fun u => .pair (.pair (x u.1.1) (.atom (item ys u.1))) (edge (item es u)))
  refine h.data.fst.fst.dflatMap h.space (fun _ => trialData)
    (fun j y => (g j).F.edges.flatMap fun e => [⟨y,e,e.u,e.v⟩,⟨y,e,e.v,e.u⟩]) ?_
  exact edges.flatMap ((h.data.fst.snd.len h.space).pull ix) trialData
    (fun m e => [⟨item ys m,e,e.u,e.v⟩,⟨item ys m,e,e.v,e.u⟩])
    (Bound.const _ 2) (sub.fst.snd.twoTrials sub.snd)

theorem Fill.advance (h : Fill src x n g ls) :
    Fast src x (fun j => .atom ((g j).advance (ls j))) := by
  let l j := (g j).trials
  let pick j := (l j).find? ((g j).validTrial (ls j))
  have list := h.toGapTask.trials
  have arg := Fast.id (fun m : Slots l => src m.1) (fun m => .pair (x m.1) (trialData (item l m)))
  have legal := (h.slots list).step arg.snd (fun m => trial_ok (h.ok m.1) (item_mem l m))
  have found := list.find (list.len h.space) (fun j => (g j).validTrial (ls j))
    (legal.congr (by simp [Gap.validTrial,l]))
  have pair := Fast.id (fun m : Present pick => src m.val)
    (fun m => .pair (x m.val) (trialData (payloadOf pick m)))
  have next := found.optMap Data.atom (fun _ => Trial.v) pair.snd.snd.snd.snd
  exact next.defaultVal h.data.snd.snd.snd.snd

def extendGap (p : Gap) (us : List Nat) := p.advance us :: us

theorem advance_ok {N : Nat} {p : Gap} (h : GapOK N p) (us : List Nat) : p.advance us < N := by
  rw [Gap.advance]
  cases eq : p.trials.find? (p.validTrial us) with
  | none => exact h.new
  | some b => exact (trial_ok h (List.mem_of_find?_eq_some eq)).new

theorem advance_shift {α : Type} (f : α → α) (u : α) (m : Nat) :
    advanceN f u (m+1) = advanceN f (f u) m := by
  induction m with
  | zero => rfl
  | succ m ih => exact congrArg f ih

theorem insert_eq (p : Gap) (us : List Nat) (u k : Nat) :
    (p.insertN k us u).1 = advanceN (extendGap p) us k := by
  induction k generalizing us u with
  | zero => rfl
  | succ k ih =>
    rw [Gap.insertN,advance_shift]
    exact ih _ _

def filled (p : Gap) := advanceN (extendGap p) p.small.vertices

theorem filled_ok {N : Nat} {p : Gap} (h : GapOK N p) (m : Nat) :
    (filled p m).length = p.small.vertices.length + m ∧ ∀ v ∈ filled p m, v < N := by
  induction m with
  | zero =>
    exact ⟨rfl,(peel_inside h.inside p.D p.Z p.F.vertices.length).1.valid⟩
  | succ m ih =>
    exact ⟨congrArg Nat.succ ih.1,List.forall_mem_cons.mpr ⟨advance_ok h _,ih.2⟩⟩

theorem GapTask.fill (h : GapTask src x n g) (quota : Counter src x k) :
    Fast src x (fun j => row Data.atom ((g j).fill (k j)).1) := by
  let count j := k j - (g j).small.vertices.length
  let ix (m : Steps count) := m.1
  let vs (m : Steps count) := filled (g m.1) m.2.val
  have start := h.small.fst
  have c : Counter src x count := quota.sub ⟨start.length,start.len h.space⟩
  have len : Bound (fun m : Steps count => src m.1) (fun m => (vs m).length) := by
    refine (((start.len h.space).add c.bound).pull ix).mono ?_
    intro m
    exact Nat.le_trans (Nat.le_of_eq (filled_ok (h.ok m.1) m.2.val).1)
      (Nat.add_le_add_left (Nat.le_of_lt m.2.isLt) _)
  have arg := Fast.id (fun m : Steps count => src m.1)
    (fun m => .pair (x m.1) (row Data.atom (vs m)))
  have sub := h.change ix arg.fst ((h.space.pull ix).extend (Foot.nats len))
  have step : Fill _ _ _ _ vs :=
    ⟨sub,arg.snd,fun m => (filled_ok (h.ok m.1) m.2.val).2⟩
  have tick := Fast.cons (a := fun m : Steps count => (g m.1).advance (vs m)) step.advance arg.snd len
  have run := c.run.iterate c.bound (row Data.atom) (fun j => filled (g j)) start tick
  exact run.congr (by intro j;dsimp only [Gap.fill];rw [insert_eq];rfl)

theorem GapTask.output (h : GapTask src x n g) (quota : Counter src x k) :
    Fast src x (fun j => tree ((g j).output (k j))) :=
  h.data.fst.marked (h.fill quota) h.space

end KMST.RAM
