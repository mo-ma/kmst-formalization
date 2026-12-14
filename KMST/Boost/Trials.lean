import KMST.Boost.Offer

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {j : Input} {v u z : Rat} {prize : Propose} {predict : Predict}

def Keeps (i : Input) (B : Rat) (_ : Rat) (o : Offer Tree) :=
  o = quote i B o.data ∧ Builds i.G o.data.vertices o.data.edges

/-- The two graph estimates used by the premium algorithm. -/
structure Estimates (i : Input) (B : Rat) (k : Nat) : Prop where
  scale : ∀ {j v t}, Later i j v → Builds i.G t.vertices t.edges →
    F j k B (pieces j B t) ≤ (1+v)*(a-(quote i B t).credit)
  transport : ∀ {j v t}, Later i j v → Builds i.G t.vertices t.edges →
    F j k B (pieces j B t) ≤
      a+W (weight (reserve i B))-X j k B-(quote i B t).credit

def Offers (i : Input) (B : Rat) (prize : Propose) :=
  ∀ u, 0 ≤ u → u ≤ top →
    let t := prize i u
    let o := quote i B t
    Builds i.G t.vertices t.edges ∧ baseGain (reserve i B) u o.credit ≤ o.credit-o.bill

def PredictionSpec (i : Input) (B : Rat) (k : Nat) (predict : Predict) :=
  ∀ {j v t}, Later i j v → Builds i.G t.vertices t.edges → Eligible i B t →
    let ts := predict i j B t
    (∀ y ∈ ts, Builds i.G y.vertices y.edges) ∧
      (Lost i k B ts → filtered j k B (reserve i B) v (quote i B t))

theorem Estimates.realizes (e : Estimates i B k) (later : Later i j v)
    {o : Offer Tree} (keep : Keeps i B u o) : Realizes j k B v o := by
  refine ⟨later.builds keep.2,?_,?_⟩
  · rw [later.parts]
    exact congrArg Offer.bill keep.1.symm
  · have bound := e.scale later keep.2
    rw [← keep.1] at bound
    exact bound

theorem Estimates.violation (e : Estimates i B k) (tree : Builds i.G t.vertices t.edges)
    (miss : Over i j k B t) :
    Violation (quote i B t).credit (quote i B t).bill (weight (reserve i B)) (relative i j) :=
  ⟨miss.later.nn,_,_,miss.high,miss.bad,e.scale miss.later tree,e.transport miss.later tree⟩

def ask (prize : Propose) (predict : Predict) (i : Input) (B : Rat) (k : Nat) :
    Query Tree Tree := fun u =>
  let t := prize i u
  let o := quote i B t
  match tryTree i k B t with
  | .inl ans => .inl ans
  | .inr j =>
    if weight (reserve i B) < 18/1000 ∧ o.credit < a then
      match helpers i k B (predict i j B t) with
      | some ans => .inl ans
      | none => .inr o
    else .inr o

theorem ask_spec (o : Opening i B k) (e : Estimates i B k) (pr : Offers i B prize)
    (repair : PredictionSpec i B k predict) :
    Sound (ask prize predict i B k) (reserve i B) (Output i B k) (Keeps i B) := by
  intro u lo hi
  let t := prize i u
  let q := quote i B t
  obtain ⟨tree,benefit⟩ := pr u lo hi
  have tree' : Builds i.G t.vertices t.edges := tree
  have ben : baseGain (reserve i B) u q.credit ≤ q.credit-q.bill := benefit
  have ans := o.tryTree tree'
  unfold ask
  dsimp only
  cases eq : tryTree i k B (prize i u) with
  | inl out => rw [show tryTree i k B t = .inl out from eq] at ans;exact ans
  | inr j =>
    rw [show tryTree i k B t = .inr j from eq] at ans
    have miss : Over i j k B t := ans
    have bad := e.violation tree' miss
    have qp : 0 ≤ q.credit := o.funds_nn _
    have keep : Keeps i B u q := ⟨rfl,tree'⟩
    simp only
    by_cases low : weight (reserve i B) < 18/1000 ∧ (quote i B (prize i u)).credit < a
    · rw [if_pos low]
      have range : Eligible i B t := ⟨qp,low.2,o.weight_nn,low.1⟩
      obtain ⟨built,bound⟩ := repair miss.later tree' range
      have sol := helpers_spec o built
      cases r : helpers i k B (predict i j B (prize i u)) with
      | some out => rw [show helpers i k B (predict i j B t) = some out from r] at sol;exact sol
      | none =>
        rw [show helpers i k B (predict i j B t) = none from r] at sol
        have floor := Rat.le_trans (benefit_floor o.reserve_nn hi) ben
        have failed := after_filter range lo floor miss.high miss.bad (e.scale miss.later tree')
          (bound sol)
        exact ⟨⟨qp,ben,⟨_,bad⟩,fun _ _ => failed⟩,keep⟩
    · rw [if_neg low]
      exact ⟨⟨qp,ben,⟨_,bad⟩,fun h l => False.elim (low ⟨h,l⟩)⟩,keep⟩

end KMST.Boost
