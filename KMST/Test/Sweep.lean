import KMST.Test.Lift

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth PrizeFlow

structure Slot where
  low : Rat
  high : Rat
  cap : Nat

def Slot.active (a : Slot) (h : Labels) (v : Nat) :=
  decide (a.low ≤ h v ∧ h v < a.high)

def Slot.scale (a : Slot) (r : Nat) (h : Labels) : Scale :=
  ⟨r,h,a.active h,a.high,a.cap⟩

structure Slot.Valid (a : Slot) : Prop where
  pos : 0 < a.low
  above : a.low < a.high
  enough : 2 * (multiplier * a.high) ≤ a.cap * a.low

def startConnection (H : Graph) (c : Connection) : Connection :=
  ⟨c.ends,promote H c.ends.seed c.path⟩

def descend (q : Scale) (G H : Graph) (c : Connection) : Connection :=
  let us := (unroll q G c.path.edges).ids
  ⟨⟨c.ends.seed,c.ends.rest ++ us⟩,lift q G H c.ends.seed c.path⟩

def sweep (r : Nat) (h old : Labels) : List Slot → Graph → Graph → Option Connection
  | [], _, _ => none
  | a :: xs, G, H =>
    let q := a.scale r h
    let p := a.scale r old
    match directTest q G with
    | some c => some (startConnection H c)
    | none =>
      (sweep r h old xs (change q G) (change p H)).map (descend q G H)

def Clear (r : Nat) (h : Labels) : List Slot → Graph → Prop
  | [], _ => True
  | a :: xs, G => directTest (a.scale r h) G = none ∧ Clear r h xs (change (a.scale r h) G)

variable {G H : Graph} {a : Slot} {r v : Nat} {h old : Labels} {xs : List Slot}

theorem Slot.mem : a.active h v = true ↔ a.low ≤ h v ∧ h v < a.high := by
  simp [Slot.active]

theorem Slot.Valid.live (ok : a.Valid) (hv : a.active h v = true) : 0 < h v := by
  have := ok.pos
  have := (Slot.mem.mp hv).1
  grind

theorem Slot.Valid.bounded (ok : a.Valid) (hr : r < G.n) (zero : h r = 0) :
    (a.scale r h).Bounded G := by
  have above : 0 < a.high := by have := ok.pos;have := ok.above;grind
  refine ⟨⟨hr,zero,above,?_⟩,?_⟩
  · intro u hu
    exact ⟨ok.live hu.2,Rat.le_of_lt (Slot.mem.mp hu.2).2⟩
  · intro us lab small
    have le : (us.length : Rat)*a.low ≤ total h us := by
      rw [← fixed_sum]
      exact sum_le (fun _ hu => (Slot.mem.mp (lab.mem _ hu).2).1)
    have bound := Rat.le_trans (Rat.le_trans le small) ok.enough
    apply Nat.le_of_not_lt
    intro ne
    have lt : (a.cap : Rat) * a.low < (us.length : Rat)*a.low :=
      Rat.mul_lt_mul_of_pos_right (Rat.natCast_lt_natCast.mpr ne) ok.pos
    exact (show ∀ x y : Rat, x ≤ y → y < x → False by intros;grind) _ _ bound lt

theorem parallel (a : Slot) (r : Nat) (h old : Labels) (size : H.n = G.n) :
    Parallel (a.scale r h) G (a.scale r old) H := by
  refine ⟨size,rfl,rfl,rfl,?_⟩
  intro u hu eq
  change old u = h u at eq
  change a.active old u = true
  rw [Slot.mem,eq]
  exact Slot.mem.mp hu.2

theorem clear_iff : sweep r h old xs G H = none ↔ Clear r h xs G := by
  induction xs generalizing G H with
  | nil => simp [sweep,Clear]
  | cons a xs ih =>
    simp only [sweep,Clear]
    cases directTest (a.scale r h) G <;> simp [ih]

theorem Clear.zero (root : Nat) (xs : List Slot) (valid : ∀ a ∈ xs, a.Valid)
    (conn : Connected G) : Clear root (fun _ => 0) xs G := by
  induction xs generalizing G with
  | nil => trivial
  | cons a xs ih =>
    obtain ⟨ok,tail⟩ := List.forall_mem_cons.mp valid
    rw [Clear]
    refine ⟨?_,ih tail (change_conn _ conn)⟩
    cases eq : directTest (a.scale root (fun _ => 0)) G with
    | none => rfl
    | some c =>
      have yes := accepts conn eq
      obtain ⟨v,hv⟩ := List.exists_mem_of_ne_nil _ yes.allowed.2.1
      have pos : (0:Rat) < 0 := ok.live (v := v) (h := fun _ => 0) (yes.allowed.2.2.1 v hv)
      exact False.elim ((by decide : ¬ (0:Rat) < 0) pos)

end KMST.Test
