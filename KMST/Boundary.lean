import KMST.Search

/-! Intersecting weak comparison systems at the two ends of a short
bracket. The rows are the nonconstant linear comparisons after solving
for the parameter. Their original strictness is forgotten at the limit.
No monotonicity or enumeration of intermediate traces is needed. -/
namespace KMST.Search

inductive Cut where
  | lower (x : Rat)
  | upper (x : Rat)
  deriving Repr

def Cut.atPoint : Cut → Rat
  | .lower x | .upper x => x

def Cut.holds (z : Rat) : Cut → Prop
  | .lower x => x ≤ z
  | .upper x => z ≤ x

def Satisfies (rows : List Cut) (z : Rat) := ∀ c ∈ rows, c.holds z
def Bounded (J : Nat) (rows : List Cut) :=
  ∀ c ∈ rows, 0 ≤ c.atPoint → c.atPoint ≤ 1 → Boundary J c.atPoint

/-- Lift the left endpoint to the largest lower constraint on the right.
The second field counts rows visited. -/
def raiseTo (a : Rat) : List Cut → Rat × Nat
  | [] => (a,0)
  | c :: cs =>
    let rest := raiseTo a cs
    match c with
    | .upper _ => (rest.1,rest.2+1)
    | .lower x => (if rest.1 < x then x else rest.1,rest.2+1)

variable {a b z : Rat} {rows : List Cut}

theorem raise_spec (ab : a ≤ b) (sat : Satisfies rows b) :
    let p := raiseTo a rows
    a ≤ p.1 ∧ p.1 ≤ b ∧ (p.1 = a ∨ Cut.lower p.1 ∈ rows) ∧
    (∀ x, Cut.lower x ∈ rows → x ≤ p.1) ∧ p.2 = rows.length := by
  induction rows with
  | nil => exact ⟨Rat.le_refl,ab,Or.inl rfl,by simp,rfl⟩
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := List.forall_mem_cons.mp sat
    obtain ⟨lo,hi,att,all,count⟩ := ih ht
    cases c with
    | upper x =>
      simp only [raiseTo,List.length_cons,count]
      exact ⟨lo,hi,att.imp_right (List.mem_cons_of_mem _),
        fun _ h => all _ ((List.mem_cons.mp h).resolve_left (by simp)),trivial⟩
    | lower x =>
      change x ≤ b at hc
      simp only [raiseTo,List.length_cons,count]
      split
      · next lt =>
        exact ⟨by grind,hc,Or.inr List.mem_cons_self,by
          intro y hy
          rcases List.mem_cons.mp hy with eq | mem
          · cases eq; exact Rat.le_refl
          · have := all _ mem;grind,trivial⟩
      · next ge =>
        exact ⟨lo,hi,att.imp_right (List.mem_cons_of_mem _),by
          intro y hy
          rcases List.mem_cons.mp hy with eq | mem
          · cases eq; grind
          · exact all _ mem,trivial⟩

theorem common {left right : List Cut} {J : Nat}
    (ha : 0 ≤ a) (ab : a ≤ b) (hb : b ≤ 1)
    (sa : Satisfies left a) (sb : Satisfies right b)
    (bl : Bounded J left) (br : Bounded J right)
    (one : ∀ x y, Boundary J x → Boundary J y →
      (a ≤ x ∧ x ≤ b) → (a ≤ y ∧ y ≤ b) → x = y) :
    let z := raiseTo a right
    a ≤ z.1 ∧ z.1 ≤ b ∧ Satisfies left z.1 ∧ Satisfies right z.1 ∧ z.2 = right.length := by
  obtain ⟨lo,hi,att,all,count⟩ := raise_spec ab sb
  let w := (raiseTo a right).1
  refine ⟨lo,hi,?_,?_,count⟩
  · intro c hc
    have h := sa c hc
    cases c with
    | lower x => exact Rat.le_trans h lo
    | upper x =>
      change a ≤ x at h
      change w ≤ x
      apply Classical.byContradiction
      intro fail
      have xw : x < w := by grind
      have xb : x ≤ b := Rat.le_trans (Rat.le_of_lt xw) hi
      have mem : Cut.lower w ∈ right := att.resolve_left (by change w ≠ a;grind)
      have h₁ := bl _ hc (Rat.le_trans ha h) (Rat.le_trans xb hb)
      have h₂ := br _ mem (Rat.le_trans ha lo) (Rat.le_trans hi hb)
      have := one x w h₁ h₂ ⟨h,xb⟩ ⟨lo,hi⟩
      grind
  · intro c hc
    cases c with
    | lower x => exact all _ hc
    | upper x => exact Rat.le_trans hi (sb _ hc)

theorem limiting_point {ask : Query} {M n cost : Nat} {r : Result} {left right : List Cut}
    (search : Invariant ask (rounds M n) cost 0 1 r)
    (sa : Satisfies left r.lo) (sb : Satisfies right r.hi)
    (bl : Bounded (bits M n) left) (br : Bounded (bits M n) right) :
    let z := raiseTo r.lo right
    r.lo ≤ z.1 ∧ z.1 ≤ r.hi ∧ Satisfies left z.1 ∧ Satisfies right z.1 ∧
      z.2 = right.length :=
  common search.left search.ordered search.right sa sb bl br (fun _ _ => unique search)

end KMST.Search
