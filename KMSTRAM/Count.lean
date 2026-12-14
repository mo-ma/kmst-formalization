import KMSTRAM.Binary

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x y z : ι → Data} {n : ι → Nat}

theorem Fast.choose (h : Fast src x (fun i => .atom (n i)))
    (zero : Fast src x y) (nonzero : Fast src x z) :
    Fast src x (fun i => if n i = 0 then y i else z i) := by
  refine h.split ?_ ?_
  · exact (nonzero.pull (fun i : {j // n j ≠ 0} => i.val)).congr
      (fun i => (if_neg i.property).symm)
  exact (zero.pull (fun i : {j // n j = 0} => i.val)).congr
    (fun i => (if_pos i.property).symm)

theorem Fast.bitLength (h : Fast src x (fun i => .atom (n i))) (mem : ∀ i, n i ∈ src i) :
    Fast src x (fun i => .atom ((n i).log2+1)) := by
  have w := h.widen mem
  unfold wide at w
  refine (h.choose (Fast.const _ _ 1) w.length).congr ?_
  intro i
  rw [width_bits]
  split <;> rfl

def addBits (m a : Nat) := m+(a.log2+1)

theorem addBits_fold (l : List Nat) (b : Nat) : l.foldl addBits b = b + bits l := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons,ih,bits,addBits,Nat.add_assoc]

theorem bits_append (l r : List Nat) : bits (l ++ r) = bits l + bits r := by
  induction l with
  | nil => simp [bits]
  | cons a l ih => rw [List.cons_append,bits,bits,ih];omega

theorem Fast.size (h : Fast src x (fun i => row Data.atom (src i))) :
    Fast src x (fun i => .atom (bits (src i))) := by
  have len : Bound src (fun i => (src i).length) :=
    (Bound.input src).mono (fun i => length_le_bits _)
  have fold := h.fold len Data.atom (fun _ => addBits) (fun _ => 0) (Fast.const _ _ 0) (by
    let sofar (j : Slots src) := partialFold src (fun _ => addBits) (fun _ => 0) j.1 j.2.val
    let env (j : Slots src) := Data.pair (x j.1) (.pair (.atom (sofar j)) (.atom (item src j)))
    let raw (j : Slots src) := src j.1
    have arg := Fast.id raw env
    have value := arg.snd.snd.bitLength (fun j => item_mem src j)
    have past : Bound raw sofar := by
      refine (Bound.input raw).mono ?_
      intro j
      have eq := congrArg bits (List.take_append_drop j.2.val (src j.1))
      rw [bits_append] at eq
      simp only [sofar,partialFold,addBits_fold,Nat.zero_add,raw]
      omega
    have cap : Bound raw (fun j => (item src j).log2+1) := by
      refine (Bound.input raw).mono ?_
      intro j
      have mem := item_mem src j
      obtain ⟨l,r,eq⟩ := List.append_of_mem mem
      change _ ≤ bits (src j.1)
      rw [eq,bits_append,bits]
      omega
    exact arg.snd.fst.add value past cap)
  exact fold.congr (by intro i;rw [addBits_fold,Nat.zero_add])

theorem count_input : Fast (fun xs : List Nat => xs) words (fun xs => .atom (bits xs)) :=
  Fast.size ((Fast.id _ words).congr (fun i => (row_words i).symm))

end KMST.RAM
