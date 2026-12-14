import KMST.Second.Interpolate

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The full per-guess control flow. Its two remaining algorithmic
dependencies are the prize tree and interpolation along one moving
piece. Both receive only known input data. -/
namespace KMST.Second
open Growth Purchase First Param Search

abbrev PrizeSolver := Input → Tree

def Wins (prize : PrizeSolver) :=
  ∀ (i : Input) (B : Rat) (k : Nat) (O : Tree),
    Metric.Ready i.G k O (rho explicit B) i.root i.required →
    Complete i.G → Guess explicit B O.cost → 0 < O.cost →
    threshold explicit B ≤ First.value i k → Bought i k B i.price O (prize i)

def buy (solve : Solver) (prize : PrizeSolver) (i : Input) (B : Rat) (k : Nat) (z x : Rat) :=
  let u := point i (priceLine B) z
  let H := prize u
  let j := boughtGraph u B H
  if size j < k then second solve u k B H
  else if z = 0 then Purchase.restore u (pieces u B H) (pruned j) k
  else if size u < k then change solve u B H k
  else orderTree (Bridge.transition u (point i (priceLine B) x) u k) i.root

def candidate (solve : Solver) (prize : PrizeSolver) (i : Input) (B : Rat) (k : Nat) : Tree :=
  match sweep i B k with
  | .answer t => t
  | .purchase z x => buy solve prize i B k z x

variable {i : Input} {B x z : Rat} {k : Nat} {O H : Tree}
  {solve : Solver} {prize : PrizeSolver}

theorem free_price (h : Bought i k B i.price O H) (zero : i.price = 0)
    (enough : k ≤ size (boughtGraph i B H)) :
    let j := boughtGraph i B H
    Good i k O.cost (Purchase.restore i (pieces i B H) (pruned j) k) := by
  intro j
  have conn : Connected j.G := connected h.ready.connected _ _ _
  have valid : j.fixed ⊆ j.vertices := h.valid
  have ok := (prune_spec conn valid).1
  have price : j.price = 0 := zero
  have eq : First.value j (size j) = First.value j k := by
    simp [First.value,Growth.lower,price,Rat.zero_mul]
  have bound : (pruned j).cost ≤ 2 * First.value j (size j) := ordinary_upper conn valid
  rw [eq] at bound
  exact full_case h Rat.le_refl h.start ok.tree ok.keep enough (.direct bound)

set_option maxHeartbeats 600000 in
theorem buy_spec (solver : Moves solve) (wins : Wins prize)
    (ready : Metric.Ready i.G k O (rho explicit B) i.root i.required) (complete : Complete i.G)
    (g : Guess explicit B O.cost) (pos : 0 < O.cost)
    (choice : First.Valid i B O.cost k (.buy z x)) :
    Good i k O.cost (buy solve prize i B k z x) := by
  obtain ⟨nn,le,above,init⟩ := choice
  let u := point i (priceLine B) z
  let H := prize u
  let j := boughtGraph u B H
  have h : Bought u k B u.price O H := wins u B k O ready complete g pos above
  have eq : u.price = z * upper B := (price i (line_nonneg g nn)).trans (line_eval B z)
  have cap : u.price ≤ upper B := by
    have upperPos := Rat.le_trans (g.errors parameters_valid).1 (Rat.le_of_lt (cap_above g pos))
    have := Rat.mul_le_mul_of_nonneg_right le upperPos
    rw [eq];grind
  change Good u k O.cost
    (if size j < k then second solve u k B H
     else if z = 0 then Purchase.restore u (pieces u B H) (pruned j) k
     else if size u < k then change solve u B H k
     else orderTree (Bridge.transition u (point i (priceLine B) x) u k) i.root)
  split
  · next small => exact second_spec solver h cap small
  · next big =>
    have enough := Nat.le_of_not_lt big
    split
    · next zero =>
      exact free_price h (by rw [eq,zero,Rat.zero_mul]) enough
    · next nz =>
      obtain ⟨atT,low,small⟩ := init.resolve_left nz
      split
      · next below => exact change_spec solver h Rat.le_refl atT (Or.inl ⟨below,enough⟩)
      · next high =>
        have known := Limiting.self i low.2.1
        obtain ⟨tree,fixed,count,cost⟩ := Bridge.transition_spec low known
          ready.connected h.valid ready.short small (Nat.le_of_not_lt high)
        exact old_case h (show First.value u k ≤ threshold explicit B by rw [show First.value u k = _ from atT];exact Rat.le_refl) tree fixed count cost

theorem candidate_spec (solver : Moves solve) (wins : Wins prize)
    (ready : Metric.Ready i.G k O (rho explicit B) i.root i.required) (complete : Complete i.G)
    (g : Guess explicit B O.cost) (pos : 0 < O.cost) :
    let t := candidate solve prize i B k
    ∃ m, k ≤ m ∧ Feasible i.G m t ∧ Witness O.cost t.cost := by
  have valid : i.fixed ⊆ i.vertices := fun _ hw =>
    List.mem_range.mpr (ready.optimal.1.tree.valid _ (ready.fixed hw))
  have outcome := sweep_spec ready.connected valid ready.capacity ready.short g pos
  unfold candidate
  cases eq : sweep i B k with
  | answer t => rw [eq] at outcome;exact outcome
  | purchase z x =>
    rw [eq] at outcome
    exact ⟨k,Nat.le_refl _,buy_spec solver wins ready complete g pos outcome⟩

end KMST.Second
