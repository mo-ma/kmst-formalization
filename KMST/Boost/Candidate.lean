import KMST.Boost.Finish

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

open Param Search

variable {prize : Propose} {predict : Predict} {O : Tree} {z : Rat}

/-- The hypotheses here are only required on a correct guess. -/
structure Instance (i : Input) (B : Rat) (k : Nat) (O : Tree) : Prop where
  ready : Metric.Ready i.G k O (rho explicit B) i.root i.required
  complete : Purchase.Complete i.G
  guess : Guess explicit B O.cost
  positive : 0 < O.cost
  quota : 0 < k

theorem Instance.setup (h : Instance i B k O) : Setup i B k := by
  refine ⟨h.ready.connected,h.complete,?_,h.ready.short,h.quota,?_⟩
  · exact fun _ hv => List.mem_range.mpr (h.ready.optimal.1.tree.valid _ (h.ready.fixed hv))
  · have le := h.guess.above
    have pos := h.positive
    exact Rat.lt_of_mul_lt_mul_left (by grind) (by decide +kernel : 0 ≤ 1+explicit.eta)

theorem Instance.atPoint (h : Instance i B k O) (p : Form) (x : Rat) :
    Instance (point i p x) B k O := ⟨h.ready,h.complete,h.guess,h.positive,h.quota⟩

theorem Instance.above_zero (h : Instance i B k O) (paid : threshold B ≤ First.value i k) :
    0 < i.price := by
  by_cases free : i.price = 0
  · obtain ⟨sk⟩ := h.ready.paths i rfl rfl
    have bound := zero_price h.ready.optimal.1 sk h.setup.valid free
    have high : O.cost ≤ unitCost B := h.guess.above
    have eq : threshold B = a*unitCost B := rfl
    rw [eq] at paid
    unfold a d at paid
    have := h.positive
    grind
  · have := i.priceNonneg;grind

def Requirements (prize : Propose) (predict : Predict) :=
  ∀ {i B k O}, Instance i B k O → Opening i B k →
    Estimates i B k ∧ Offers i B prize ∧ PredictionSpec i B k predict

def Good (i : Input) (k : Nat) (B : Rat) (t : Tree) :=
  (∃ m, k ≤ m ∧ Feasible i.G m t) ∧ 100000*t.cost ≤ 193135*B

theorem Output.good (h : Setup i B k) (s : Output i B k t) : Good i k B t :=
  ⟨⟨k,Nat.le_refl _,s.tree⟩,s.cost_bound h.pos Rat.le_refl⟩

def firstLine (B : Rat) := priceLine (seedBudget B)

def continueAt (prize : Propose) (predict : Predict) (i : Input) (B : Rat)
    (k : Nat) (z x : Rat) : Tree × Nat :=
  let u := point i (firstLine B) z
  if size u < k then runPremiums prize predict u B k
  else (orderTree (Bridge.transition u (point i (firstLine B) x) u k) i.root,0)

theorem continue_spec (h : Instance i B k O) (req : Requirements prize predict)
    (ok : First.Valid i (seedBudget B) (seedBudget B) k (.buy z x)) :
    Good i k B (continueAt prize predict i B k z x).1 := by
  obtain ⟨nn,le,above,init⟩ := ok
  let u := point i (firstLine B) z
  have inst : Instance u B k O := h.atPoint _ _
  rw [seed_exact] at above
  have pos := inst.above_zero above
  have eq : u.price = z * upper (seedBudget B) :=
    (price i (line_nonneg (seed_guess h.setup.pos) nn)).trans (line_eval _ _)
  have nz : z ≠ 0 := by intro e;rw [eq,e,Rat.zero_mul] at pos;grind
  obtain ⟨atT,low,small⟩ := init.resolve_left nz
  rw [seed_exact] at atT
  have high : u.price ≤ upper B := by
    have bound := seed_high h.setup.pos
    have := Rat.mul_le_mul_of_nonneg_right le
      (Rat.le_trans h.setup.rho_bound.1 (Rat.le_of_lt bound.1))
    rw [eq]
    grind
  change Good u k B (continueAt prize predict i B k z x).1
  rw [continueAt]
  split
  · next short =>
    have opening : Opening u B k :=
      ⟨inst.setup,h.ready.capacity,atT,short,pos,high⟩
    obtain ⟨est,pr,pred⟩ := req inst opening
    exact (runPremiums_spec opening est pr pred).good inst.setup
  · next big =>
    obtain ⟨tree,fixed,count,cost⟩ := Bridge.transition_spec low (Limiting.self i low.2.1)
      h.ready.connected h.setup.valid h.ready.short small (Nat.le_of_not_lt big)
    have below : First.value u k ≤ threshold B := by rw [show First.value u k = _ from atT];exact Rat.le_refl
    exact (inst.setup.ordinary below tree fixed count cost).good inst.setup

def candidate (prize : Propose) (predict : Predict) (i : Input) (B : Rat) (k : Nat) :
    Tree × Nat :=
  match First.sweep i (seedBudget B) k with
  | .answer t => (t,0)
  | .purchase z x => continueAt prize predict i B k z x

theorem candidate_calls (prize : Propose) (predict : Predict) (i : Input) (B : Rat) (k : Nat) :
    (candidate prize predict i B k).2 ≤ 28 := by
  rw [candidate]
  split
  · exact Nat.zero_le _
  · rw [continueAt]
    split
    · exact runPremiums_calls _ _ _ _ _
    · exact Nat.zero_le _

theorem candidate_spec (h : Instance i B k O) (req : Requirements prize predict) :
    Good i k B (candidate prize predict i B k).1 := by
  have spec := h.setup.initial h.ready.capacity
  rw [candidate,First.sweep]
  cases eq : First.search i (seedBudget B) k with
  | direct t =>
    rw [eq,First.Valid] at spec
    obtain ⟨m,le,ok,bound⟩ := spec
    exact ⟨⟨m,le,ok⟩,seed_direct h.setup.pos bound⟩
  | buy z x =>
    rw [eq] at spec
    exact continue_spec h req spec
  | transition z x y =>
    rw [eq,First.Valid] at spec
    obtain ⟨_,_,below,l,r,lo,hi⟩ := spec
    rw [seed_exact] at below
    obtain ⟨tree,fixed,num,cost⟩ := Bridge.transition_spec l r h.ready.connected h.setup.valid
      h.ready.short lo hi
    have later := h.setup.atPoint (firstLine B) z
    have out := later.ordinary below tree fixed num cost
    exact out.back.good h.setup

end KMST.Boost
