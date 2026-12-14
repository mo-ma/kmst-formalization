import KMST.Moving.Replay

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Moving
open Growth Search Param

abbrev Space (g : Segment) (h : Draft) (D B : Nat) :=
  Room g.input g.price (.constant 0) h.body D B

variable {g : Segment} {h : Draft} {x : Rat} {a : Slot} {D B J : Nat}

theorem cap_fit (r : Space g h D B) (ha : a ∈ slots g) :
    Fits D B (a.cap g) := by
  cases a with
  | payer => exact r.price
  | edge b =>
    have hb : b ∈ arcs g := by simpa [slots] using ha
    rw [Slot.cap]
    rcases List.mem_append.mp hb with left|right
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp left
      exact ⟨r.cost _ he,Word.zero _ _⟩
    · obtain ⟨e,he,rfl⟩ := List.mem_map.mp right
      unfold copy;split
      · exact Fits.zero _ _
      · split
        · exact ⟨Word.zero _ _,r.cost _ he⟩
        · exact ⟨r.cost _ he,Word.zero _ _⟩

theorem slack_fit (r : Space g h D B) (ha : a ∈ slots g) :
    Fits D (B+B) (slackLine g h a) := (cap_fit r ha).minus (r.masses _)

theorem wait_fit (r : Space g h D B) (ha : a ∈ slots g) (ls : List Nat) :
    Fits (D*2) (4*B) (waitLine g h ls a) := by
  have gap := slack_fit r ha
  unfold waitLine;split
  · exact gap.half.mono (by omega)
  · exact (gap.widen 2).mono (by omega)

theorem proposal_mem {ls : List Nat} (ha : a ∈ proposals g h x ls) :
    a ∈ slots g := (List.mem_filter.mp (List.mem_filter.mp ha).1).1

theorem checks_fit (r : Space g h D B) (x : Rat)
    (maxSize : B * span g.input.G.n ≤ 2^J) : ∀ f ∈ checks g h x, f.Sized J := by
  have big := room_large B g.input.G.n
  intro f hf
  rcases List.mem_append.mp hf with old | extra
  · exact r.checks_fit x maxSize _ old
  rcases List.mem_append.mp extra with sl | pair
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp sl
    exact (slack_fit r he).sized r.pos (by omega)
  · obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp pair
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    exact ((wait_fit r (proposal_mem hb) _).minus
      (wait_fit r (proposal_mem ha) _)).sized (by have := r.pos;omega) (by omega)

theorem advance_room (r : Space g h D B) (hit : winner g h x = some a) :
    Space g (advance g x h a) (D*2) (B*span g.input.G.n) := by
  have big := room_large B g.input.G.n
  refine ⟨by have := r.pos;omega,fun e he => ((r.cost e he).widen 2).mono (by omega),
    (r.price.widen 2).mono (by omega),(r.cutoff.widen 2).mono (by omega),?_⟩
  intro q
  have le := Nat.mul_le_mul_left (4*B) (active_length g.input g.price x h.body)
  have := next_room B g.input.G.n
  exact (amount_extend ((r.masses q).widen 2) (wait_fit r (selected hit) _)
    (sites h.body (Param.active g.input g.price x h.body))).mono (by omega)

theorem follow_fit (r : Space g h D B) (n : Nat) (x : Rat)
    (bound : B*(span g.input.G.n)^(n+1) ≤ 2^J) :
    ∀ f ∈ (follow g x n h).tests, f.Sized J := by
  have now : B*span g.input.G.n ≤ 2^J := by
    have pos : 0 < span g.input.G.n := Nat.pow_pos (by decide)
    have le := Nat.pow_le_pow_right pos (show 1 ≤ n+1 by omega)
    rw [Nat.pow_one] at le
    exact Nat.le_trans (Nat.mul_le_mul_left B le) bound
  induction n generalizing h D B with
  | zero => exact by simp [follow]
  | succ n ih =>
    rw [follow]
    cases eq : winner g h x with
    | none => exact checks_fit r x now
    | some a =>
      have b : B*span g.input.G.n*(span g.input.G.n)^(n+1) ≤ 2^J := by
        rw [Nat.mul_assoc,Nat.mul_comm (span g.input.G.n),← Nat.pow_succ]
        exact bound
      have next : B*span g.input.G.n*span g.input.G.n ≤ 2^J := by
        have le := Nat.pow_le_pow_right (show 0 < span g.input.G.n from Nat.pow_pos (by decide))
          (show 1 ≤ n+1 by omega)
        rw [Nat.pow_one] at le
        exact Nat.le_trans (Nat.mul_le_mul_left _ le) b
      have tail := ih (advance_room r eq) b next
      exact List.forall_mem_append.mpr ⟨checks_fit r x now,tail⟩

def digitsFor (g : Segment) := precision g.input g.price (.constant 0)
def system (g : Segment) (x : Rat) := rows x (record g x).tests

theorem sized (g : Segment) (x : Rat) :
    ∀ f ∈ system g x, f.Sized (Search.bits (digitsFor g) g.input.G.n) := by
  apply rows_sized
  exact follow_fit (g := g) (h := init) (input_room _ _ _) _ x
    (bits_bound (digitsFor g) g.input.G.n)

theorem diffs_count (d : Slot → Form) (xs : List Slot) :
    (diffs d xs).length = xs.length ^ 2 := by
  have bound (ys : List Slot) :
      (ys.flatMap (fun a => xs.map (fun b => (d b).minus (d a)))).length =
        ys.length * xs.length := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [Nat.pow_two];exact bound _

def allowance (g : Segment) := perEvent g.input + ((slots g).length + (slots g).length^2)

theorem check_count (g : Segment) (h : Draft) (x : Rat) :
    (checks g h x).length ≤ allowance g := by
  have le (ls : List Nat) : (proposals g h x ls).length ≤ (slots g).length := by
    unfold proposals
    exact Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)
  simp only [checks,List.length_append,List.length_map,diffs_count,allowance]
  exact Nat.add_le_add (Param.check_count _ _ _ _)
    (Nat.add_le_add_left (Nat.pow_le_pow_left (le _) _) _)

theorem rows_count (g : Segment) (x : Rat) :
    (system g x).length ≤ 2*(2*g.input.G.n*allowance g) := by
  have bound (n : Nat) (h : Draft) : (follow g x n h).tests.length ≤ n * allowance g := by
    induction n generalizing h with
    | zero => simp [follow]
    | succ n ih =>
      rw [follow,Nat.succ_mul]
      have now := check_count g h x
      cases winner g h x with
      | none => exact Nat.le_trans now (Nat.le_add_left _ _)
      | some a =>
        simp only [List.length_append]
        rw [Nat.add_comm (n*allowance g)]
        exact Nat.add_le_add now (ih _)
  exact Nat.le_trans (rows_length _ _) (Nat.mul_le_mul_left 2 (bound _ _))

theorem allowance_eq (g : Segment) :
    let m := g.input.G.edges.length
    let n := g.input.G.n
    allowance g = (m+n+(m+n)^2) + (m+m+n+(m+m+n)^2) := by
  simp [allowance,expense,slots,arcs,Input.vertices,Nat.add_assoc]

end KMST.Moving
