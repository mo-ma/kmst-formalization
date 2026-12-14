import KMSTRAM.Fire
import KMST.Bit.Ordinary

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Param Growth Search
set_option autoImplicit false

def prefixRun (i : Input) (p : Form) (x : Rat) (n : Nat) :=
  (follow i p x n start).out

def ceilingBits (i : Input) (p : Form) :=
  Search.bits (precision i p (.constant 0)) i.G.n

def FormSmall (m : Nat) (f : Form) := Bit.Small m f.base ∧ Bit.Small m f.slope

structure HistorySize (i : Input) (n m : Nat) (h : Param.History) : Prop where
  count : h.phases.length ≤ n
  charges : h.trace.length ≤ n*i.G.n
  recorded : h.recorded.length ≤ n
  inside : h.recorded ⊆ i.G.edges
  times : ∀ a ∈ h.trace, FormSmall m a.2
  phases : ∀ a ∈ h.phases, a.leaders.length ≤ i.G.n ∧ FormSmall m a.duration

variable {i : Input} {p : Form} {x : Rat} {a : Resource} {n : Nat}

theorem follow_succ (i : Input) (p : Form) (x : Rat) (n : Nat) (h : Param.History) :
    (follow i p x (n+1) h).out = Stage.update i p x (follow i p x n h).out := by
  induction n generalizing h with
  | zero =>
    rw [follow,follow]
    unfold Stage.update
    dsimp only
    cases Param.winner i p x h <;> rfl
  | succ n ih =>
    rw [follow]
    conv => rhs;rw [follow]
    cases eq : Param.winner i p x h with
    | none => dsimp only;rw [Stage.update,eq]
    | some a => exact ih _

theorem prefix_succ (i : Input) (p : Form) (x : Rat) (n : Nat) :
    prefixRun i p x (n+1) = Stage.update i p x (prefixRun i p x n) :=
  follow_succ _ _ _ _ _

theorem event_precision (cap : n ≤ 2*i.G.n)
    (hit : winner i p x (prefixRun i p x n) = some a) :
    FormSmall (ceilingBits i p) (Stage.times i p x (prefixRun i p x n) a) := by
  let u := Form.constant 0
  obtain ⟨d,b,le,high,room⟩ := Bit.final_room (input_room i p u)
    (common_size (data i p u)).2.1 n x
  have price := room.delay_fit (selected_mem hit) (active i p x (prefixRun i p x n))
  have top : b * Param.span i.G.n ≤ 2^ceilingBits i p := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ high) ?_
    rw [Nat.mul_assoc,← Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by unfold Param.span;exact Nat.pow_pos (by decide)) (Nat.succ_le_succ cap))) (bits_bound _ _)
  have := room_large b i.G.n
  have pos : 0 < d*2 := Nat.mul_pos room.pos (by decide)
  have den : d*2 ≤ 2^ceilingBits i p := by omega
  have num : 4*b ≤ 2^ceilingBits i p := by omega
  exact ⟨Bit.from_word price.base pos den num,Bit.from_word price.slope pos den num⟩

theorem prefix_size (i : Input) (p : Form) (x : Rat) (n : Nat) (cap : n ≤ 2*i.G.n) :
    HistorySize i n (ceilingBits i p) (prefixRun i p x n) := by
  induction n with
  | zero =>
    change HistorySize i 0 _ start
    constructor <;> simp [start]
  | succ n ih =>
    have bound : n ≤ 2*i.G.n := by omega
    let h := prefixRun i p x n
    have old : HistorySize i n (ceilingBits i p) h := ih bound
    rw [prefix_succ,Stage.update]
    cases hit : winner i p x (prefixRun i p x n) with
    | none =>
      exact ⟨Nat.le_succ_of_le old.count,Nat.le_trans old.charges
        (Nat.mul_le_mul_right _ (Nat.le_succ _)),Nat.le_succ_of_le old.recorded,
        old.inside,old.times,old.phases⟩
    | some a =>
      have fit := event_precision bound hit
      have picked := selected_mem hit
      let ls := active i p x h
      let d := Stage.times i p x h a
      have len : (sites h ls).length ≤ i.G.n := active_length i p x h
      change HistorySize i (n+1) _ (Param.advance h ls a d)
      constructor
      · exact Nat.succ_le_succ old.count
      · simp only [Param.advance,List.length_append,List.length_map,Nat.succ_mul]
        have := old.charges
        omega
      · have := old.recorded
        simp only [Param.advance]
        cases a <;> simp only [List.length_cons] <;> omega
      · simp only [Param.advance]
        cases a with
        | payer => exact old.inside
        | edge e =>
          have he : e ∈ i.G.edges := by simpa [Input.resources] using picked
          intro b hb
          rcases List.mem_cons.mp hb with rfl|hb
          · exact he
          exact old.inside hb
      · intro b hb
        rcases List.mem_append.mp hb with new|prev
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp new
          exact fit
        exact old.times _ prev
      · intro b hb
        rcases List.mem_cons.mp hb with rfl|prev
        · have size : ls.length ≤ i.G.n := by simpa [sites] using len
          exact ⟨size,fit⟩
        exact old.phases _ prev

end KMST.RAM
