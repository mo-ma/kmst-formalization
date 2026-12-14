import KMSTRAM.While
import KMSTRAM.Range

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

def binary (n : Nat) : List Nat :=
  if h : n = 0 then [] else n%2 :: binary (n/2)
termination_by n
decreasing_by omega

def wide (n : Nat) := row Data.atom (binary n)
def width (n : Nat) := (binary n).length

@[simp] theorem binary_zero : binary 0 = [] := by rw [binary];simp
@[simp] theorem width_zero : width 0 = 0 := by simp [width]

theorem binary_pos {n : Nat} (h : n ≠ 0) : binary n = n%2 :: binary (n/2) := by
  rw [binary,dif_neg h]

theorem width_succ {n : Nat} (h : n ≠ 0) : width n = width (n/2) + 1 := by
  rw [width,binary_pos h,List.length_cons];rfl

theorem width_log {n : Nat} (h : n ≠ 0) : width n = n.log2 + 1 := by
  rw [width_succ h,Nat.log2_def]
  split
  · rw [width_log (show n/2 ≠ 0 by omega)]
  · rw [show n/2 = 0 by omega,width_zero]
termination_by n
decreasing_by omega

theorem width_bits (n : Nat) : n.log2+1 = if n = 0 then 1 else width n := by
  by_cases h : n = 0
  · subst n;rfl
  rw [if_neg h,width_log h]

theorem width_le {n b : Nat} (h : n < 2^b) : width n ≤ b := by
  by_cases z : n = 0
  · simp [z]
  rw [width_log z]
  exact (Nat.log2_lt z).mpr h

theorem width_lt (n : Nat) : n < 2^width n := by
  by_cases h : n = 0
  · simp [h]
  rw [width_log h]
  exact Nat.lt_log2_self

theorem span_mem {n : Nat} {xs : List Nat} (h : n ∈ xs) : n ≤ span xs := by
  have := member h
  unfold span
  omega

structure ScanWord where
  src : List Nat
  n : Nat
  acc : List Nat
  fits : n ≤ span src
  size : width n + acc.length ≤ bits src

namespace ScanWord

def payload (i : ScanWord) := row Data.atom i.acc
def result (i : ScanWord) := row Data.atom ((binary i.n).reverse ++ i.acc)

abbrev Live := {i : ScanWord // i.n ≠ 0}

def step (i : Live) : ScanWord where
  src := i.val.src
  n := i.val.n / 2
  acc := i.val.n % 2 :: i.val.acc
  fits := Nat.le_trans (Nat.div_le_self _ _) i.val.fits
  size := by
    have sz := i.val.size
    rw [width_succ i.property] at sz
    rw [List.length_cons]
    omega

theorem scan : Fast src (fun i => .pair (.atom i.n) i.payload) result := by
  refine Fast.untilZero n payload result (fun i => width i.n)
    ((Bound.input src).mono (fun i => Nat.le_trans (Nat.le_add_right _ _) i.size))
    ?_ step (fun _ => rfl) ?_ ?_ ?_
  · intro i h;simp [payload,result,h]
  · intro i
    simp [result,step,binary_pos i.property]
  · intro i
    change width (i.val.n/2) < width i.val.n
    rw [width_succ i.property]
    exact Nat.lt_succ_self _
  let arg (i : Live) := Data.pair (.atom i.val.n) (row Data.atom i.val.acc)
  have id := Fast.id (fun i : Live => i.val.src) arg
  have two := Fast.const (fun i : Live => i.val.src) arg 2
  have half := id.fst.raw two .div (fun i => Nat.le_trans (Nat.div_le_self _ _) i.val.fits)
  have digit := id.fst.raw two .mod (fun i => Nat.le_trans (Nat.mod_le _ _) i.val.fits)
  exact half.pair (Fast.cons (a := fun i : Live => i.val.n%2) digit id.snd
    ((Bound.input _).mono (fun i => Nat.le_trans (Nat.le_add_left _ _) i.val.size)))

end ScanWord

variable {ι : Type} {src : ι → List Nat} {x : ι → Data} {n : ι → Nat}

theorem Fast.widen (h : Fast src x (fun i => .atom (n i))) (mem : ∀ i, n i ∈ src i) :
    Fast src x (fun i => wide (n i)) := by
  let scan (i : ι) : ScanWord := ⟨src i,n i,[],span_mem (mem i),width_le (word_bound (mem i))⟩
  have scanResult := (h.pair (Fast.nil src x Data.atom)).comp (ScanWord.scan.pull scan)
  have rev : Fast src x (fun i => row Data.atom (binary (n i)).reverse) :=
    scanResult.congr (by intro i; simp [scan,ScanWord.result])
  have size : Bound src (fun i => (binary (n i)).reverse.length) := by
    refine (Bound.input src).mono ?_
    intro i
    rw [List.length_reverse]
    exact width_le (word_bound (mem i))
  exact (rev.reverse size).congr (by intro i;simp [wide])

end KMST.RAM
