import KMSTRAM.Boost.Prize

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

/-- Cost contract for the two returned trees. The index type can in particular
range over all valid inputs. Code and polynomial bounds must be uniform. -/
def RepairFast (repair : Boost.Repair) :=
  ∀ {ι : Type} {src : ι → List Nat} {x : ι → Data} {i : ι → Input} {vs : ι → List Nat},
    PremiumJob src x i → Fast src x (fun j => row Data.atom (vs j)) →
      (∀ j, vs j ⊆ (i j).vertices) →
      Fast src x (fun j => .pair (tree (repair (i j) (vs j)).1) (tree (repair (i j) (vs j)).2))

structure Predictor (repair : Boost.Repair) : Prop where
  correct : Boost.PredictionLemma repair
  cost : RepairFast repair

variable {repair : Boost.Repair} {ts : ι → List Tree}

theorem Problem.prependHelper (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (cost : Fraction src x B)
    (data : Fast src x (fun j => tree (a j))) (ok : ∀ j, Builds (i j).G (a j).vertices (a j).edges)
    (tail : Fast src x (fun j => optional tree (Boost.helpers (i j) (k j) (B j) (ts j)))) :
    Fast src x (fun j => optional tree (Boost.helpers (i j) (k j) (B j) (a j :: ts j))) := by
  have test := (h.tryTree valid quota cost data ok).1
  refine (test.isSome.branch test tail).congr ?_
  intro j
  rw [Boost.helpers]
  cases Boost.tryTree (i j) (k j) (B j) (a j) <;> rfl

theorem PremiumJob.repairPair (h : PremiumJob src x i) (solver : Predictor repair)
    (quota : Counter src x k) (cost : Fraction src x B)
    (nodes : Fast src x (fun j => row Data.atom (vs j))) (ok : ∀ j, vs j ⊆ (i j).vertices)
    (tail : Fast src x (fun j => optional tree (Boost.helpers (i j) (k j) (B j) (ts j)))) :
    Fast src x (fun j => optional tree (Boost.helpers (i j) (k j) (B j)
      ((repair (i j) (vs j)).1 :: (repair (i j) (vs j)).2 :: ts j))) := by
  have out := solver.cost h nodes ok
  have spec j := solver.correct _ _ (h.conn j) (h.full j) (ok j)
  exact h.prependHelper h.valid quota cost out.fst (fun j => (spec j).1.1)
    (h.prependHelper h.valid quota cost out.snd (fun j => (spec j).2.1.1) tail)

theorem PremiumJob.predict (h : PremiumJob src x i) (solver : Predictor repair)
    (quota : Counter src x k) (cost : Fraction src x B)
    (data : Fast src x (fun j => tree (a j))) (ok : ∀ j, Builds (i j).G (a j).vertices (a j).edges)
    (next : Problem src x g) (same : ∀ j, (g j).G = (i j).G) (fixed : ∀ j, (g j).fixed = (i j).fixed) :
    Fast src x (fun j => optional tree (Boost.helpers (i j) (k j) (B j)
      (Boost.predict repair (i j) (g j) (B j) (a j)))) := by
  have valid j : (g j).fixed ⊆ (g j).vertices := by
    rw [fixed,Input.vertices,same]
    exact h.valid j
  have sub j : (a j).vertices ⊆ (i j).vertices :=
    fun _ hv => List.mem_range.mpr ((ok j).valid _ hv)
  have nodes := h.minimize next valid data.fst (fun j w hw => by rw [same];exact (ok j).valid _ hw)
  have small j : Boost.minimize (i j) (g j) (a j).vertices ⊆ (i j).vertices :=
    List.Subset.trans (optimize_sub _ _ _ _ _).subset (sub j)
  exact h.repairPair solver quota cost data.fst sub
    (h.repairPair (ts := fun _ => []) solver quota cost nodes small (Fast.fixed _ _ (optional tree none)))

end KMST.RAM
