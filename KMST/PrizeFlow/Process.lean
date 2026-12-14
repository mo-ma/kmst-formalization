import KMST.PrizeFlow.Progress

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

/-! The bounded event loop. A strategy supplies the metric-test
selection and the accompanying history updates. The clock checks
progress itself and gives priority to immediate tight edges. -/
namespace KMST.PrizeFlow
open Growth

structure Offer where
  endpoints : Set
  path : Tree
  drop : Rat

structure State (α : Type) where
  budget : Budget
  shadow : Cash
  data : α

inductive Event where
  | ordinary (z : Alarm)
  | extra (o : Offer)

structure Strategy (α : Type) where
  initial : Input → α
  choose : Input → State α → Option Offer
  update : Input → State α → Event → α

variable {α : Type}

def initial (i : Input) (P : Strategy α) : State α :=
  ⟨Budget.beginWith (prize i),start (fun _ => 0),P.initial i⟩

def Allowed (i : Input) (s : State α) (o : Offer) :=
  o.endpoints.valid i ∧ crossesSet s.shadow o.endpoints ∧ 0 < o.drop

instance (i : Input) (s : State α) (o : Offer) : Decidable (Allowed i s o) := by
  unfold Allowed Set.valid crossesSet;infer_instance

def select (i : Input) (P : Strategy α) (s : State α) :=
  (P.choose i s).filter (fun o => decide (Allowed i s o))

def instant : Option Alarm → Bool
  | none => false
  | some z => decide (z.time = 0)

def event (i : Input) (P : Strategy α) (s : State α) : Option Event :=
  let e := next i s.budget
  if instant e then e.map Event.ordinary
  else match select i P s with
  | none => e.map Event.ordinary
  | some o => some (.extra o)

def applyEvent (i : Input) (P : Strategy α) (s : State α) (e : Event) : State α :=
  match e with
  | .ordinary z =>
    ⟨act i s.budget z explicit.beta,s.shadow,P.update i s e⟩
  | .extra o =>
    ⟨s.budget.add i o.endpoints explicit.beta o.drop,merge i s.shadow o.endpoints 0,
      P.update i s e⟩

def loop (i : Input) (P : Strategy α) : Nat → State α → State α × Nat
  | 0,s => (s,0)
  | n+1,s =>
    match event i P s with
    | none => (s,0)
    | some e =>
      let r := loop i P n (applyEvent i P s e)
      (r.1,r.2+1)

def execute (i : Input) (P : Strategy α) := loop i P (limit i.G.n) (initial i P)

def remaining (i : Input) (s : State α) := potential i s.budget.cash s.shadow

structure Valid (i : Input) (s : State α) : Prop where
  budget : Budget.Sound i (prize i) explicit.beta s.budget
  cap : Bounded i s.budget.trace
  shadow : Regular i s.shadow

variable {i : Input} {P : Strategy α} {s : State α} {e : Event}

theorem initial_valid (i : Input) (P : Strategy α) : Valid i (initial i P) := by
  refine ⟨Budget.initial (prize_root i) (fun v _ => prize_nn i v) _,?_,
    regular_start rfl (fun _ _ => Rat.le_refl)⟩
  exact fun f _ => f.nonneg

theorem selected (h : event i P s = some e) :
    match e with
    | .ordinary z => next i s.budget = some z ∧
        (z.time = 0 ∨ select i P s = none)
    | .extra o => select i P s = some o ∧ instant (next i s.budget) = false ∧ Allowed i s o := by
  unfold event at h
  dsimp only at h
  split at h
  · rename_i yes
    obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [hz] at yes
    exact ⟨hz,Or.inl (of_decide_eq_true yes)⟩
  · rename_i no
    cases hit : select i P s with
    | none =>
      rw [hit] at h
      obtain ⟨z,hz,rfl⟩ := Option.map_eq_some_iff.mp h
      exact ⟨hz,Or.inr rfl⟩
    | some o =>
      rw [hit] at h
      cases h
      exact ⟨rfl,Bool.eq_false_iff.mpr no,of_decide_eq_true (Option.filter_eq_some_iff.mp hit).2⟩

theorem finished (h : event i P s = none) :
    next i s.budget = none ∧ select i P s = none := by
  unfold event at h
  dsimp only at h
  cases he : next i s.budget <;> cases hs : select i P s <;>
    simp [he,hs,instant] at h ⊢ <;> split at h <;> contradiction

theorem Valid.step (ok : Valid i s) (h : event i P s = some e) :
    Valid i (applyEvent i P s e) ∧ remaining i (applyEvent i P s e) < remaining i s := by
  have chosen := selected h
  cases e with
  | ordinary z =>
    have ev := chosen.1
    have paid := ok.budget.advance (affordable ev ok.cap)
    have bounded := stays_bounded ev ok.cap
    refine ⟨⟨?_,?_,ok.shadow⟩,ordinary_progress ok.budget.regular ok.cap ev _ _⟩
    · change Budget.Sound _ _ _ (act i s.budget z explicit.beta)
      rw [act]
      cases eq : z.item with
      | payer => exact paid
      | edge f =>
        have mem := (edge_hit ev ok.cap eq).1
        exact paid.add (valid_pair mem) (by rw [Rat.mul_zero];exact Rat.le_refl)
    · change Bounded i (act i s.budget z explicit.beta).trace
      rw [act];cases z.item <;> exact bounded
  | extra o =>
    obtain ⟨_,_,valid,diff,pos⟩ := chosen
    have nn := Rat.mul_nonneg parameters_valid.beta_bounds.1 (Rat.le_of_lt pos)
    exact ⟨⟨ok.budget.add valid nn,ok.cap,ok.shadow.merge valid Rat.le_refl⟩,
      purchase_progress ok.budget.regular ok.shadow valid diff _⟩

theorem loop_spec (P : Strategy α) (ok : Valid i s) {n : Nat} (fuel : remaining i s ≤ n) :
    let r := loop i P n s
    Valid i r.1 ∧ event i P r.1 = none ∧ r.2 + remaining i r.1 ≤ remaining i s := by
  induction n generalizing s with
  | zero =>
    have stop : event i P s = none := by
      cases eq : event i P s with
      | none => rfl
      | some e => have lt := (ok.step eq).2;omega
    exact ⟨ok,stop,by simp [loop]⟩
  | succ n ih =>
    rw [loop]
    cases h : event i P s with
    | none => exact ⟨ok,h,by simp⟩
    | some e =>
      obtain ⟨nextOk,lt⟩ := ok.step h
      obtain ⟨last,stop,work⟩ := ih nextOk (by omega)
      refine ⟨last,stop,?_⟩
      dsimp only
      omega

theorem execute_spec (conn : Connected i.G) (P : Strategy α) :
    let r := execute i P
    Valid i r.1 ∧ Complete i r.1.budget.cash ∧ select i P r.1 = none ∧ r.2 ≤ limit i.G.n := by
  have bound : remaining i (initial i P) ≤ limit i.G.n := potential_bound _ _ _
  obtain ⟨ok,stop,work⟩ := loop_spec P (initial_valid i P) bound
  obtain ⟨endClock,no⟩ := finished stop
  exact ⟨ok,stopped conn ok.budget.regular endClock,no,
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans work bound)⟩

theorem execute_induction {R : State α → Prop} (start : R (initial i P))
    (keep : ∀ s e, Valid i s → R s → event i P s = some e → R (applyEvent i P s e)) :
    R (execute i P).1 := by
  have aux (n : Nat) (s : State α) (ok : Valid i s) (inv : R s) : R (loop i P n s).1 := by
    induction n generalizing s with
    | zero => exact inv
    | succ n ih =>
      rw [loop]
      cases h : event i P s with
      | none => exact inv
      | some e => exact ih _ (ok.step h).1 (keep s e ok inv h)
  exact aux _ _ (initial_valid i P) start

theorem execute_spent (conn : Connected i.G) (P : Strategy α) {O : Tree}
    (tree : Builds i.G O.vertices O.edges) (root : i.root ∈ O.vertices) :
    let a := (execute i P).1.budget
    prices.coeff * mass (run i).trace (assigned i O.vertices) - a.locked +
      explicit.beta * a.drops O.vertices ≤ O.cost := by
  obtain ⟨ok,done,_⟩ := execute_spec conn P
  rw [← prize_eq i tree.distinct]
  exact ok.budget.spent (O := O) ok.cap done tree root

end KMST.PrizeFlow
