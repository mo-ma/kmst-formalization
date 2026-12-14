import KMST.Boost.Trials

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {predict : Predict} {prize : Propose} {l r' : Endpoint Tree}

def combine (predict : Predict) (i : Input) (B : Rat) (k : Nat)
    (l r : Endpoint Tree) : Tree :=
  let v := increment (reserve i B) l
  let j := raised i v
  match partialSearch i k B v l.offer.data with
  | some ans => ans
  | none =>
    let swap := finalExchange j k B l r
    if 0 < excess j k B then
      (helpers i k B (predict i j B l.offer.data)).getD swap
    else swap

theorem Ends.combine (e : Ends (reserve i B) (Keeps i B) l r')
    (z : weight (reserve i B) < 18/1000) (gap : r'.premium-l.premium ≤ tol)
    (o : Opening i B k) (est : Estimates i B k) (repair : PredictionSpec i B k predict) :
    Output i B k (Boost.combine predict i B k l r') := by
  let v := increment (reserve i B) l
  let j := raised i v
  have nn := o.reserve_nn
  have vp : 0 ≤ v := Rat.le_trans (Rat.le_of_lt e.pos) (e.pair z gap).choose.lower
  have later : Later i j v := raised_later i vp
  have paid : ∀ j u, Later i j u → u ≤ v →
      F j k B (pieces j B l.offer.data) + bill B (pieces i B l.offer.data) ≤ a := by
    intro j u h le
    have bound := e.affordable nn z gap (est.realizes h e.lc) le
    rw [h.parts] at bound ⊢
    exact bound
  have ans := o.partialSearch e.lc.2 vp paid
  unfold Boost.combine
  dsimp only
  cases eq : partialSearch i k B (increment (reserve i B) l) l.offer.data with
  | some out => rw [show partialSearch i k B v l.offer.data = some out from eq] at ans;exact ans
  | none =>
    rw [show partialSearch i k B v l.offer.data = none from eq] at ans
    have finish (last : 0 < X j k B → filtered j k B (reserve i B) v l.offer) :
        Output i B k (finalExchange j k B l r') :=
      later.output (e.settle nn z gap (later.setup o.toSetup) (est.realizes later e.lc)
        (est.realizes later e.rc) ans last)
    simp only
    split
    · have range : Eligible i B l.offer.data := by
        unfold Eligible
        rw [← e.lc.1]
        exact ⟨e.left.nonneg,e.small,o.weight_nn,z⟩
      obtain ⟨trees,bound⟩ := repair later e.lc.2 range
      have ok := helpers_spec o trees
      change Output i B k ((helpers i k B (predict i j B l.offer.data)).getD _)
      cases hr : helpers i k B (predict i j B l.offer.data) with
      | some out => rw [hr] at ok;exact ok
      | none =>
        rw [hr] at ok
        have last := bound ok
        rw [← e.lc.1] at last
        exact finish (fun _ => last)
    · next low =>
      apply finish
      intro xp
      have := (Rat.lt_div_iff o.unit).mp xp
      exact False.elim (low (by rw [Rat.zero_mul] at this;exact this))

def runPremiums (prize : Propose) (predict : Predict) (i : Input) (B : Rat) (k : Nat) :
    Tree × Nat :=
  let s := search (ask prize predict i B k)
  let ans := match s.1 with
    | .inl t => t
    | .inr b => combine predict i B k b.small b.large
  (ans,s.2)

theorem runPremiums_calls (prize : Propose) (predict : Predict) (i : Input) (B : Rat) (k : Nat) :
    (runPremiums prize predict i B k).2 ≤ 28 := search_calls _

theorem runPremiums_spec (o : Opening i B k) (e : Estimates i B k)
    (pr : Offers i B prize) (repair : PredictionSpec i B k predict) :
    Output i B k (runPremiums prize predict i B k).1 := by
  have ans := search_spec (ask_spec o e pr repair)
  unfold runPremiums
  dsimp only
  cases eq : (search (ask prize predict i B k)).1 with
  | inl t => rw [eq] at ans;exact ans
  | inr b =>
    rw [eq,Finished] at ans
    exact ans.2.1.combine ans.1 ans.2.2 o e repair

end KMST.Boost
