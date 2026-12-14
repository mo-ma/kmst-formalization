import KMST.Param.Coefficients

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Param
open Search Growth

structure Room (i : Input) (p threshold : Form) (h : History) (D B : Nat) : Prop where
  pos : 0 < D
  cost : ∀ e ∈ i.G.edges, Word D B e.weight
  price : Fits D B p
  cutoff : Fits D B threshold
  masses : ∀ q, Fits D B (amount h.trace q)

def value (i : Input) (p : Form) (k : Nat) (h : History) :=
  (amount h.trace (nonroot i)).minus (p.times (i.G.n-k))

def comparison (i : Input) (p threshold : Form) (k : Nat) (h : History) :=
  (value i p k h).minus threshold

def tests (i : Input) (p threshold : Form) (k : Nat) (x : Rat) :=
  let log := record i p x
  comparison i p threshold k log.out :: log.tests

variable {i : Input} {p u : Form} {h : History} {x : Rat} {a : Resource}
  {B C D J M : Nat}

theorem Room.gap_fit (r : Room i p u h D B) (ha : a ∈ i.resources) :
    Fits D (B+B) (gap i p h a) := by
  apply Fits.minus _ (r.masses _)
  cases a with
  | edge e =>
    have he : e ∈ i.G.edges := by simpa [Input.resources] using ha
    exact ⟨r.cost _ he,Word.zero _ _⟩
  | payer => exact r.price

theorem Room.delay_fit (r : Room i p u h D B) (ha : a ∈ i.resources) (ls : List Nat) :
    Fits (D*2) (4*B) (delay i p h ls a) := by
  have g := r.gap_fit ha
  unfold delay;split
  · exact g.half.mono (by omega)
  · exact (g.widen 2).mono (by omega)

theorem proposal_mem {ls : List Nat} (ha : a ∈ proposals i p h ls x) :
    a ∈ i.resources := (List.mem_filter.mp (List.mem_filter.mp ha).1).1

theorem Room.checks_fit (r : Room i p u h D B) (x : Rat)
    (maxSize : B * span i.G.n ≤ 2^J) : ∀ f ∈ checks i p x h, f.Sized J := by
  have big := room_large B i.G.n
  intro f hf
  rcases List.mem_append.mp hf with g | pair
  · obtain ⟨e,he,rfl⟩ := List.mem_map.mp g
    exact (r.gap_fit he).sized r.pos (by omega)
  · obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp pair
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    exact ((r.delay_fit (proposal_mem hb) _).minus
      (r.delay_fit (proposal_mem ha) _)).sized (by have := r.pos;omega) (by omega)

theorem Room.compare_fit (r : Room i p u h D B) (k : Nat)
    (maxSize : B * span i.G.n ≤ 2^J) : (comparison i p u k h).Sized J := by
  have h₁ := Nat.mul_le_mul_left B (Nat.sub_le i.G.n k)
  have h₂ := next_room B i.G.n
  rw [Nat.mul_assoc] at h₂
  exact (((r.masses _).minus (r.price.times _)).minus r.cutoff).sized r.pos (by omega)

theorem active_length (i : Input) (p : Form) (x : Rat) (h : History) :
    (sites h (active i p x h)).length ≤ i.G.n := by
  rw [sites,List.length_map,active,leaders]
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

theorem Room.fire_room (r : Room i p u h D B) (hit : winner i p x h = some a) :
    Room i p u (fire i p x h a) (D*2) (B*span i.G.n) := by
  have big := room_large B i.G.n
  refine ⟨by have := r.pos;omega,fun e he => ((r.cost e he).widen 2).mono (by omega),
    (r.price.widen 2).mono (by omega),(r.cutoff.widen 2).mono (by omega),?_⟩
  intro q
  have le := Nat.mul_le_mul_left (4*B) (active_length i p x h)
  have := next_room B i.G.n
  exact (amount_extend ((r.masses q).widen 2) (r.delay_fit (selected_mem hit) _)
    (sites h (active i p x h))).mono (by omega)

theorem Room.follow_fit (r : Room i p u h D B) (n k : Nat) (x : Rat)
    (bound : B*(span i.G.n)^(n+1) ≤ 2^J) :
    (comparison i p u k (follow i p x n h).out).Sized J ∧
    ∀ f ∈ (follow i p x n h).tests, f.Sized J := by
  have now : B*span i.G.n ≤ 2^J := by
    have pos : 0 < span i.G.n := Nat.pow_pos (by decide)
    have le := Nat.pow_le_pow_right pos (show 1 ≤ n+1 by omega)
    rw [Nat.pow_one] at le
    exact Nat.le_trans (Nat.mul_le_mul_left B le) bound
  induction n generalizing h D B with
  | zero => exact ⟨r.compare_fit k now,by simp [follow]⟩
  | succ n ih =>
    rw [follow]
    cases eq : winner i p x h with
    | none => exact ⟨r.compare_fit k now,r.checks_fit x now⟩
    | some a =>
      have b : B*span i.G.n*(span i.G.n)^(n+1) ≤ 2^J := by
        rw [Nat.mul_assoc,Nat.mul_comm (span i.G.n),← Nat.pow_succ]
        exact bound
      have next : B*span i.G.n*span i.G.n ≤ 2^J := by
        have le := Nat.pow_le_pow_right (show 0 < span i.G.n from Nat.pow_pos (by decide))
          (show 1 ≤ n+1 by omega)
        rw [Nat.pow_one] at le
        exact Nat.le_trans (Nat.mul_le_mul_left _ le) b
      obtain ⟨cmp,tail⟩ := ih (r.fire_room eq) b next
      exact ⟨cmp,List.forall_mem_append.mpr ⟨r.checks_fit x now,tail⟩⟩

theorem tests_sized (r : Room i p u start D (2^M)) (k : Nat) (x : Rat) :
    ∀ f ∈ rows x (tests i p u k x), f.Sized (Search.bits M i.G.n) := by
  apply rows_sized
  exact List.forall_mem_cons.mpr (r.follow_fit _ k x (bits_bound M i.G.n))

end KMST.Param
