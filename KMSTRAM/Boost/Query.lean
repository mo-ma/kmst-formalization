import KMSTRAM.Boost.Predict

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

variable {repair : Boost.Repair}
open Boost (Endpoint quote ask predict reserve weight top)

def endpoint (i : Input) (B r : Rat) : Endpoint Tree := ⟨r,quote i B (premium i r)⟩
def response (repair : Boost.Repair) (i : Input) (k : Nat) (B : Rat) :=
  ask premium (Boost.predict repair) i B k

theorem failed_eq {i g : Input} {k : Nat} {B : Rat} {a : Tree}
    (eq : Boost.tryTree i k B a = .inr g) : failure i k B a = g := by
  unfold Boost.tryTree at eq
  unfold failure
  cases e : Boost.attempt i (Purchase.pieces i B a) B (First.upper B) k <;>
    simp [e,failedAt] at eq ⊢ <;> exact eq

theorem response_offer {i : Input} {k : Nat} {B r : Rat} {o : Boost.Offer Tree}
    (eq : response repair i k B r = .inr o) : o = (endpoint i B r).offer := by
  unfold response ask at eq
  dsimp only at eq
  split at eq
  · contradiction
  · split at eq
    · split at eq
      · contradiction
      · exact (Sum.inr.inj eq).symm
    · exact (Sum.inr.inj eq).symm

theorem PremiumJob.query (h : PremiumJob src x i) (solver : Predictor repair)
    (quota : Counter src x k) (cost : Fraction src x B) (r : Rat) :
    Fast src x (fun j => optional tree (response repair (i j) (k j) (B j) r).getLeft?) := by
  obtain ⟨p,ok⟩ := h.prize r
  have trial := h.tryTree h.valid quota cost p ok
  have test := (Decides.price (h.reserve cost).weight (.const _ _ (18/1000))).and
    (Decides.price (h.credit cost p) (.const _ _ Boost.a))
  have retry := h.predict solver quota cost p ok trial.2 (fun j => (failure_same _ _ _ _).1)
    (fun j => (failure_same _ _ _ _).2)
  refine (trial.1.isSome.branch trial.1
    (test.branch retry (Fast.fixed _ _ (optional tree none)))).congr ?_
  intro j
  unfold response ask
  dsimp only
  cases eq : Boost.tryTree (i j) (k j) (B j) (premium (i j) r) with
  | inl => rfl
  | inr g =>
    rw [failed_eq eq]
    simp only [Sum.getLeft?,Option.isSome_none,Bool.false_eq_true,if_false]
    split
    · cases Boost.helpers (i j) (k j) (B j) (Boost.predict repair (i j) g (B j) (premium (i j) r)) <;> rfl
    · rfl

end KMST.RAM
