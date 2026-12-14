import KMST.Support.Step
import KMST.Accounts

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Finite support reduction for the history distribution, §6.7.
Besides the individual coordinates, a constant coordinate tracks
normalization. The account of any comparison tree is preserved. -/
namespace KMST.Support
open Growth

variable {α : Type} {xs ys zs : List (Weight α)} {fs : List (α → Rat)}

def loop (fs : List (α → Rat)) : Nat → List (Weight α) → List (Weight α) × Nat
  | 0,xs => (xs,0)
  | n+1,xs =>
    if fs.length < xs.length then
      let z := loop fs n (step fs xs)
      (z.1,z.2+1)
    else (xs,0)

theorem Preserves.trans (a : Preserves fs xs ys) (b : Preserves fs ys zs) :
    Preserves fs xs zs :=
  ⟨List.Subset.trans b.sub a.sub,b.safe,
    fun f h => (b.agree f h).trans (a.agree f h)⟩

theorem loop_spec (fs : List (α → Rat)) (safe : Safe xs) {n : Nat} (fuel : xs.length ≤ n) :
    let p := loop fs n xs
    Preserves fs xs p.1 ∧ p.1.length ≤ fs.length ∧ p.1.length + p.2 ≤ xs.length := by
  induction n generalizing xs with
  | zero =>
    exact ⟨⟨List.Subset.refl _,safe,fun _ _ => rfl⟩,show xs.length ≤ fs.length by omega,
      Nat.le_refl _⟩
  | succ n ih =>
    rw [loop]
    split
    · rename_i large
      obtain ⟨ok,short⟩ := step_spec safe large
      obtain ⟨more,bound,work⟩ := ih ok.safe (by omega)
      exact ⟨ok.trans more,bound,Nat.succ_le_of_lt (Nat.lt_of_le_of_lt work short)⟩
    · exact ⟨⟨List.Subset.refl _,safe,fun _ _ => rfl⟩,Nat.le_of_not_gt (by assumption),
        Nat.le_refl _⟩

def coordinates (vs : List Nat) (acct : α → Nat → Rat) :=
  (fun _ : α => (1 : Rat)) :: vs.map (fun v a => acct a v)

def compress (vs : List Nat) (acct : α → Nat → Rat) (xs : List (Weight α)) :=
  loop (coordinates vs acct) xs.length xs

def Law (xs : List (Weight α)) := Safe xs ∧ total Weight.mass xs = 1

def onSet (acct : α → Nat → Rat) (us : List Nat) (a : α) := total (acct a) us

theorem avg_const (xs : List (Weight α)) :
    avg xs (fun _ => 1) = total Weight.mass xs := by
  apply total_congr
  intro _ _
  exact Rat.mul_one _

theorem avg_add (xs : List (Weight α)) (f g : α → Rat) :
    avg xs (fun a => f a + g a) = avg xs f + avg xs g := by
  simp only [avg,Rat.mul_add,total_add]

theorem avg_empty (xs : List (Weight α)) :
    avg xs (fun _ => 0) = 0 :=
  total_zero (fun _ _ => Rat.mul_zero _)

theorem aggregate {vs : List Nat} {acct : α → Nat → Rat}
    (ok : Preserves (coordinates vs acct) xs ys) {us : List Nat} (sub : us ⊆ vs) :
    avg ys (onSet acct us) = avg xs (onSet acct us) := by
  induction us with
  | nil => exact (avg_empty ys).trans (avg_empty xs).symm
  | cons v us ih =>
    obtain ⟨hv,rest⟩ := List.cons_subset.mp sub
    have eq := ok.agree _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,hv,rfl⟩))
    change avg ys (fun a => acct a v + onSet acct us a) =
      avg xs (fun a => acct a v + onSet acct us a)
    rw [avg_add,avg_add,ih rest,eq]

theorem compress_spec (vs : List Nat) (acct : α → Nat → Rat) (law : Law xs) :
    let p := compress vs acct xs
    Law p.1 ∧ p.1.map Weight.item ⊆ xs.map Weight.item ∧
      p.1.length ≤ vs.length + 1 ∧ p.1.length + p.2 ≤ xs.length ∧
      ∀ us ⊆ vs, avg p.1 (onSet acct us) = avg xs (onSet acct us) := by
  obtain ⟨ok,bound,work⟩ := loop_spec (coordinates vs acct) law.1 (Nat.le_refl _)
  have norm := ok.agree _ List.mem_cons_self
  rw [avg_const,avg_const,law.2] at norm
  simp only [coordinates,List.length_cons,List.length_map] at bound
  exact ⟨⟨ok.safe,norm⟩,ok.sub,bound,work,fun _ h => aggregate ok h⟩

end KMST.Support
