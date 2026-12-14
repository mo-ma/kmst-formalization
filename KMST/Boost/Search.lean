import KMST.Boost.Premium

namespace KMST.Boost
set_option autoImplicit false

variable {j z t u x y v s b : Rat}

/-- A purchase response retains the original tree, the starting credit
and its half-bill. The true optimum is not available to this search. -/
structure Offer (α : Type) where
  data : α
  credit : Rat
  bill : Rat

structure Endpoint (α : Type) where
  premium : Rat
  offer : Offer α

structure Bracket (α : Type) where
  small : Endpoint α
  large : Endpoint α

abbrev Query (α β : Type) := Rat → β ⊕ Offer α
abbrev Result (α β : Type) := (β ⊕ Bracket α) × Nat

variable {α β : Type} {ask : Query α β} {ν : Rat} {good : β → Prop}
  {check : Rat → Offer α → Prop}

def loop (ask : Query α β) : Nat → Endpoint α → Endpoint α → Result α β
  | 0,l,r => (.inr ⟨l,r⟩,0)
  | n+1,l,r =>
    let mid := (l.premium+r.premium)/2
    match ask mid with
    | .inl ans => (.inl ans,1)
    | .inr o =>
      let m : Endpoint α := ⟨mid,o⟩
      let next := if o.credit < a then loop ask n m r else loop ask n l m
      (next.1,next.2+1)

def search (ask : Query α β) : Result α β :=
  match ask 0 with
  | .inl ans => (.inl ans,1)
  | .inr left =>
    match ask top with
    | .inl ans => (.inl ans,2)
    | .inr right =>
      let next := loop ask 26 ⟨0,left⟩ ⟨top,right⟩
      (next.1,next.2+2)

theorem loop_calls (ask : Query α β) (n : Nat) (l r : Endpoint α) :
    (loop ask n l r).2 ≤ n := by
  induction n generalizing l r with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [loop]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · simp only
      split <;> exact Nat.succ_le_succ (ih _ _)

/-- One prize call per query. This syntactic count holds on all guesses. -/
theorem search_calls (ask : Query α β) : (search ask).2 ≤ 28 := by
  rw [search];split
  · simp
  · split
    · simp
    · exact Nat.add_le_add_right (loop_calls _ _ _ _) 2

/-- The `check` field may retain any property of the returned tree that
will be needed by the intermediate-price search. -/
structure Rejected (ν t : Rat) (o : Offer α) : Prop where
  nonneg : 0 ≤ o.credit
  benefit : baseGain ν t o.credit ≤ o.credit-o.bill
  violated : ∃ u, Violation o.credit o.bill (weight ν) u
  small : weight ν < 18/1000 → o.credit < a → Failed o.credit (weight ν) t

def Sound (ask : Query α β) (ν : Rat) (good : β → Prop)
    (check : Rat → Offer α → Prop) :=
  ∀ t, 0 ≤ t → t ≤ top →
    match ask t with
    | .inl ans => good ans
    | .inr o => Rejected ν t o ∧ check t o

structure Ends (ν : Rat) (check : Rat → Offer α → Prop) (l r : Endpoint α) : Prop where
  lo : 0 ≤ l.premium
  le : l.premium ≤ r.premium
  pos : 0 < r.premium
  hi : r.premium ≤ top
  left : Rejected ν l.premium l.offer
  lc : check l.premium l.offer
  right : Rejected ν r.premium r.offer
  rc : check r.premium r.offer
  small : l.offer.credit < a
  large : a ≤ r.offer.credit

def Complete (ν : Rat) (good : β → Prop) (check : Rat → Offer α → Prop)
    (width : Rat) : β ⊕ Bracket α → Prop
  | .inl ans => good ans
  | .inr b => Ends ν check b.small b.large ∧ b.large.premium-b.small.premium ≤ width

theorem loop_spec (sound : Sound ask ν good check) (n : Nat)
    {l r : Endpoint α} (h : Ends ν check l r) {d : Rat}
    (width : r.premium-l.premium ≤ 2^n*d) :
    Complete ν good check d (loop ask n l r).1 := by
  induction n generalizing l r with
  | zero => rw [Rat.pow_zero,Rat.one_mul] at width;exact ⟨h,width⟩
  | succ n ih =>
    let mid := (l.premium+r.premium)/2
    have ml : l.premium ≤ mid := by have := h.le;unfold mid;grind
    have mr : mid ≤ r.premium := by have := h.le;unfold mid;grind
    have mp : 0 < mid := by have := h.pos;have := h.lo;unfold mid;grind
    have ok := sound mid (Rat.le_of_lt mp) (Rat.le_trans mr h.hi)
    rw [Rat.pow_succ] at width
    have a1 : r.premium-mid ≤ 2^n*d := by unfold mid;grind
    have a2 : mid-l.premium ≤ 2^n*d := by unfold mid;grind
    rw [loop]
    cases res : ask mid with
    | inl ans =>
      rw [res] at ok
      exact ok
    | inr o =>
      rw [res] at ok
      have yes : Rejected ν mid o ∧ check mid o := ok
      simp only
      split
      · exact ih (l := ⟨mid,o⟩) (r := r)
          ⟨Rat.le_of_lt mp,mr,h.pos,h.hi,yes.1,yes.2,h.right,h.rc,by assumption,h.large⟩ a1
      · exact ih (l := l) (r := ⟨mid,o⟩)
          ⟨h.lo,ml,mp,Rat.le_trans mr h.hi,h.left,h.lc,yes.1,yes.2,h.small,
            show a ≤ o.credit by grind⟩ a2

def Finished (ν : Rat) (good : β → Prop) (check : Rat → Offer α → Prop) :
    β ⊕ Bracket α → Prop
  | .inl ans => good ans
  | .inr b => weight ν < 18/1000 ∧ Ends ν check b.small b.large ∧
      b.large.premium-b.small.premium ≤ tol

theorem search_spec (sound : Sound ask ν good check) :
    Finished ν good check (search ask).1 := by
  have hi : 0 < top := by decide +kernel
  have first := sound 0 Rat.le_refl (Rat.le_of_lt hi)
  rw [search]
  cases l : ask 0 with
  | inl ans => rw [l] at first;exact first
  | inr small =>
    rw [l] at first
    have left : Rejected ν 0 small ∧ check 0 small := first
    obtain ⟨_,bad⟩ := left.1.violated
    obtain ⟨bound,low⟩ := first_small left.1.benefit bad
    have last := sound top (Rat.le_of_lt hi) Rat.le_refl
    simp only
    cases r : ask top with
    | inl ans => rw [r] at last;exact last
    | inr large =>
      rw [r] at last
      have right : Rejected ν top large ∧ check top large := last
      have big : a ≤ large.credit := by
        by_cases small : large.credit < a
        · exact False.elim (no_top (right.1.small bound small))
        · grind
      have h : Ends ν check ⟨0,small⟩ ⟨top,large⟩ :=
        ⟨Rat.le_refl,Rat.le_of_lt hi,hi,Rat.le_refl,left.1,left.2,right.1,right.2,low,big⟩
      have width : top-0 ≤ (2:Rat)^26*tol := by decide +kernel
      have res := loop_spec sound 26 h (d := tol) width
      change Finished ν good check (loop ask 26 ⟨0,small⟩ ⟨top,large⟩).1
      cases eq : (loop ask 26 ⟨0,small⟩ ⟨top,large⟩).1 with
      | inl ans => rw [eq] at res;exact res
      | inr b => rw [eq] at res;exact ⟨bound,res⟩

theorem Ends.pair {l r : Endpoint α} (h : Ends ν check l r) (z : weight ν < 18/1000)
    (gap : r.premium-l.premium ≤ tol) :
    Pair l.offer.credit (weight ν) l.premium r.premium :=
  ⟨h.left.small z h.small,gap,h.le,h.hi,h.pos⟩

theorem Ends.large_negative {l r : Endpoint α} (h : Ends ν check l r) :
    r.offer.credit - r.offer.bill < 0 := by
  obtain ⟨_,fail⟩ := h.right.violated
  exact fail.bad h.large

end KMST.Boost
