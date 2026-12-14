import KMSTRAM.Select

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Classical
set_option autoImplicit false

noncomputable def flag (p : Prop) := Data.atom (if p then 1 else 0)
def Decides {ι : Type} (src : ι → List Nat) (x : ι → Data) (p : ι → Prop) :=
  Fast src x (fun i => flag (p i))

variable {ι κ α : Type} {src : ι → List Nat} {x y z : ι → Data}
  {p q : ι → Prop} {a b : ι → Nat} {f g : ι → Rat}

theorem flag_eq (p : Prop) [Decidable p] : flag p = .atom (if p then 1 else 0) := by
  by_cases h : p <;> simp [flag,h]

namespace Decides

theorem pull (h : Decides src x p) (r : κ → ι) :
    Decides (fun i => src (r i)) (fun i => x (r i)) (fun i => p (r i)) := Fast.pull h r

theorem comp (h : Decides src y p) (l : Fast src x y) : Decides src x p := l.comp h

theorem congr (h : Decides src x p) (eq : ∀ i, p i ↔ q i) : Decides src x q :=
  (show p = q from funext (fun i => propext (eq i))) ▸ h

theorem branch (h : Decides src x p) [DecidablePred p] (yes : Fast src x y) (no : Fast src x z) :
    Fast src x (fun i => if p i then y i else z i) := by
  have test : Fast src x (fun i => .atom (if p i then 1 else 0)) :=
    Fast.congr h (fun _ => flag_eq _)
  exact (test.choose no yes).congr (by intro i;by_cases b : p i <;> simp [b])

theorem casesOn (h : Decides src x p)
    (yes : Fast (fun j : Subtype p => src j.val) (fun j => x j.val) (fun j => y j.val))
    (no : Fast (fun j : {i // ¬ p i} => src j.val) (fun j => x j.val) (fun j => y j.val)) :
    Fast src x y := by
  unfold Decides flag at h
  exact h.branches yes no

theorem neg (h : Decides src x p) : Decides src x (fun i => ¬ p i) :=
  (h.branch (Fast.fixed _ _ (.atom 0)) (Fast.fixed _ _ (.atom 1))).congr
    (by intro i;by_cases b : p i <;> simp [b,flag])

theorem and (h : Decides src x p) (k : Decides src x q) :
    Decides src x (fun i => p i ∧ q i) :=
  (h.branch k (Fast.fixed _ _ (.atom 0))).congr
    (by intro i;by_cases b : p i <;> simp [b,flag])

theorem or (h : Decides src x p) (k : Decides src x q) :
    Decides src x (fun i => p i ∨ q i) :=
  (h.branch (Fast.fixed _ _ (.atom 1)) k).congr
    (by intro i;by_cases b : p i <;> simp [b,flag])

theorem eq (l : Fast src x (fun i => .atom (a i))) (r : Fast src x (fun i => .atom (b i))) :
    Decides src x (fun i => a i = b i) :=
  (l.eq r).congr (fun _ => (flag_eq _).symm)

theorem lt (l : Fast src x (fun i => .atom (a i))) (r : Fast src x (fun i => .atom (b i))) :
    Decides src x (fun i => a i < b i) :=
  (l.lt r).congr (fun _ => (flag_eq _).symm)

theorem price (l : Fraction src x f) (r : Fraction src x g) :
    Decides src x (fun i => f i < g i) :=
  (l.lt r).congr (fun _ => (flag_eq _).symm)

theorem priceLE (l : Fraction src x f) (r : Fraction src x g) :
    Decides src x (fun i => f i ≤ g i) :=
  (price r l).neg.congr (by intro i;grind)

end Decides
variable {xs : ι → List α} {e : α → Data} {v : ι → Option α}

theorem Decides.any (h : Fast src x (fun i => row e (xs i)))
    (cap : Bound src (fun i => (xs i).length)) (r : ι → α → Prop)
    (step : Decides (fun j : Slots xs => src j.1)
      (fun j => .pair (x j.1) (e (item xs j))) (fun j => r j.1 (item xs j))) :
    Decides src x (fun i => ∃ u ∈ xs i, r i u) := by
  refine h.suffix cap (fun i l => flag (∃ u ∈ l, r i u))
    ((Fast.fixed _ _ (.atom 0)).congr (by intro i;simp [flag])) ?_
  let env (j : Slots xs) := Data.pair (x j.1) (.pair (row e (item xs j :: after xs j))
    (flag (∃ u ∈ after xs j, r j.1 u)))
  have arg := Fast.id (fun j : Slots xs => src j.1) env
  have tail : Decides (fun j : Slots xs => src j.1) env (fun j => ∃ u ∈ after xs j, r j.1 u) :=
    arg.snd.snd
  have go := (step.comp (arg.fst.pair arg.snd.fst.uncons.fst)).or tail
  exact Fast.congr go (by intro j;simp)

theorem Decides.mem {ns : ι → List Nat} (l : Fast src x (fun i => .atom (a i)))
    (h : Fast src x (fun i => row Data.atom (ns i)))
    (cap : Bound src (fun i => (ns i).length)) : Decides src x (fun i => a i ∈ ns i) := by
  have env := Fast.id (fun j : Slots ns => src j.1) (fun j => .pair (x j.1) (.atom (item ns j)))
  have compare := Decides.eq (env.fst.comp (l.pull (fun j : Slots ns => j.1))) env.snd
  exact (Decides.any h cap (fun i u => a i = u) compare).congr (by simp)

def optional (e : α → Data) : Option α → Data
  | none => .pair (.atom 0) (.atom 0)
  | some a => .pair (.atom 1) (e a)

theorem Fast.some {a' : ι → α} (h : Fast src x (fun i => e (a' i))) :
    Fast src x (fun i => optional e (Option.some (a' i))) :=
  (Fast.const _ _ 1).pair h

theorem Fast.isSome (h : Fast src x (fun i => optional e (v i))) :
    Decides src x (fun i => (v i).isSome) := by
  let payload (o : Option α) := match o with
    | none => Data.atom 0
    | Option.some a => e a
  have val := h.congr (z := fun i => .pair (flag (v i).isSome) (payload (v i)))
    (by intro i;cases eq : v i <;> simp [optional,flag,payload,eq])
  exact val.fst

theorem Fast.get (h : Fast src x (fun i => optional e (v i))) (hv : ∀ i, (v i).isSome) :
    Fast src x (fun i => e ((v i).get (hv i))) := by
  have val := h.congr (z := fun i => .pair (.atom 1) (e ((v i).get (hv i))))
    (by
      have aux (u : Option α) (hu : u.isSome) :
          optional e u = .pair (.atom 1) (e (u.get hu)) := by
        cases u with
        | none => contradiction
        | some => rfl
      exact fun i => aux _ (hv i))
  exact val.snd

end KMST.RAM
