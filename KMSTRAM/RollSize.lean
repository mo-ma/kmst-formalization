import KMSTRAM.RollStep

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
open Moving (Segment Draft Slot)
set_option autoImplicit false

theorem HistorySize.advance {i : Input} {n m : Nat} {h : Param.History} {ls : List Nat}
    {a : Resource} {d : Form} (old : HistorySize i n m h) (picked : a ∈ i.resources)
    (len : (sites h ls).length ≤ i.G.n) (fit : FormSmall m d) :
    HistorySize i (n+1) m (Param.advance h ls a d) := by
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

namespace Roll
variable {g : Segment} {d : Draft} {x : Rat} {a : Slot} {D B n : Nat}

def state (g : Segment) (x : Rat) (n : Nat) := (Moving.follow g x n Moving.init).out

theorem follow_succ (g : Segment) (x : Rat) (n : Nat) (d : Draft) :
    (Moving.follow g x (n+1) d).out = update g x (Moving.follow g x n d).out := by
  induction n generalizing d with
  | zero =>
    rw [Moving.follow,Moving.follow]
    unfold update
    dsimp only
    cases Moving.winner g d x <;> rfl
  | succ n ih =>
    rw [Moving.follow]
    conv => rhs;rw [Moving.follow]
    cases eq : Moving.winner g d x with
    | none => dsimp only;rw [update,eq]
    | some a => exact ih _

theorem state_succ (g : Segment) (x : Rat) (n : Nat) :
    state g x (n+1) = update g x (state g x n) := follow_succ _ _ _ _

theorem final_room (r : Moving.Space g d D B) (le : D ≤ B) (n : Nat) (x : Rat) :
    ∃ p b, p ≤ b ∧ b ≤ B * Param.span g.input.G.n ^ n ∧
      Moving.Space g (Moving.follow g x n d).out p b := by
  have base (B n : Nat) : B ≤ B * Param.span g.input.G.n ^ n :=
    Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.pow_pos (by decide)))
  induction n generalizing d D B with
  | zero => exact ⟨_,_,le,base _ _,r⟩
  | succ n ih =>
    rw [Moving.follow]
    cases hit : Moving.winner g d x with
    | none => exact ⟨_,_,le,base _ _,r⟩
    | some a =>
      have cap : D*2 ≤ B*Param.span g.input.G.n := by have := room_large B g.input.G.n;omega
      obtain ⟨p,b,db,bnd,later⟩ := ih (Moving.advance_room r hit) cap
      rw [Nat.pow_succ,Nat.mul_comm (Param.span _ ^ _),← Nat.mul_assoc]
      exact ⟨p,b,db,bnd,later⟩

theorem precision (cap : n ≤ 2*g.input.G.n)
    (hit : Moving.winner g (state g x n) x = some a) :
    FormSmall (ceilingBits g.input g.price) (times g x (state g x n) a) := by
  let i := g.input
  let p := g.price
  let u := Form.constant 0
  obtain ⟨d,b,le,high,room⟩ := final_room (g := g) (d := Moving.init)
    (input_room i p u) (common_size (data i p u)).2.1 n x
  have price := Moving.wait_fit room (Moving.selected hit) (Moving.crew g x (state g x n))
  have top : b * Param.span g.input.G.n ≤ 2^ceilingBits g.input g.price := by
    refine Nat.le_trans (Nat.mul_le_mul_right _ high) ?_
    rw [Nat.mul_assoc,← Nat.pow_succ]
    exact Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right
      (by unfold Param.span;exact Nat.pow_pos (by decide)) (Nat.succ_le_succ cap))) (bits_bound _ _)
  have := room_large b g.input.G.n
  have pos : 0 < d*2 := Nat.mul_pos room.pos (by decide)
  have den : d*2 ≤ 2^ceilingBits g.input g.price := by omega
  have num : 4*b ≤ 2^ceilingBits g.input g.price := by omega
  exact ⟨Bit.from_word price.base pos den num,Bit.from_word price.slope pos den num⟩

structure Size (g : Segment) (n : Nat) (d : Draft) : Prop where
  past : HistorySize (g.atFee 0) n (ceilingBits g.input g.price) d.body
  count : d.taken.length ≤ n
  inside : d.taken ⊆ Moving.arcs g

theorem size (g : Segment) (x : Rat) (n : Nat) (cap : n ≤ 2*g.input.G.n) :
    Size g n (state g x n) := by
  induction n with
  | zero =>
    change Size g 0 Moving.init
    refine ⟨?_,Nat.le_refl _,by simp [Moving.init]⟩
    constructor <;> simp [Moving.init,start]
  | succ n ih =>
    have bound : n ≤ 2*g.input.G.n := by omega
    have old := ih bound
    rw [state_succ,update]
    cases hit : Moving.winner g (state g x n) x with
    | none =>
      have prev := old.past
      exact ⟨⟨Nat.le_succ_of_le prev.count,Nat.le_trans prev.charges
        (Nat.mul_le_mul_right _ (Nat.le_succ _)),Nat.le_succ_of_le prev.recorded,
        prev.inside,prev.times,prev.phases⟩,Nat.le_succ_of_le old.count,old.inside⟩
    | some a =>
      have taken := Moving.selected hit
      have len := active_length g.input g.price x (state g x n).body
      refine ⟨old.past.advance (fee_mem taken 0) len (precision bound hit),?_,?_⟩
      · cases a
        · exact Nat.succ_le_succ old.count
        · exact Nat.le_succ_of_le old.count
      · cases a with
        | payer => exact old.inside
        | edge arc =>
          exact List.cons_subset.mpr ⟨by simpa [Moving.slots] using taken,old.inside⟩

end Roll
end KMST.RAM
