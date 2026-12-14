import KMST.Boost.Saved

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable {X : List Nat} {a b c : Nat → Nat} {u v w : Nat}
    {S R : State} {i : Input}

def marked (X : List Nat) (c : Nat → Nat) (v : Nat) := ∃ w ∈ X, c w = c v

theorem marked_at (c : Nat → Nat) (hw : w ∈ X) : marked X c w := ⟨w,hw,rfl⟩

theorem marked.along (m : marked X c w) (eq : c w = c v) : marked X c v := by
  obtain ⟨p,hp,same⟩ := m
  exact ⟨p,hp,same.trans eq⟩

/-- At every recorded cut in time an unmarked component has a single
attachment. A marked component contains its own attachment points. -/
structure Compatible (X : List Nat) (c a : Nat → Nat) : Prop where
  inPlace : ∀ v, marked X c v → a v ∈ X ∧ c (a v) = c v
  unified : ∀ v w, ¬marked X c v → c v = c w → a v = a w

structure Anchors (X : List Nat) (S : State) (a : Nat → Nat) : Prop where
  fixed : ∀ v ∈ X, a v = v
  localTo : ∀ v, S.color (a v) = S.color v
  current : Compatible X S.color a
  paths : ∀ q : Nat → Bool, (∀ e ∈ S.recorded, a e.u = a e.v → q e.u = q e.v) →
    ∀ v, q v = q (a v)

structure Merge (S R : State) (u v : Nat) : Prop where
  distinct : S.color u ≠ S.color v
  same : ∀ x y, R.color x = R.color y ↔
    S.color x = S.color y ∨ (S.color x = S.color u ∧ S.color y = S.color v) ∨
      (S.color x = S.color v ∧ S.color y = S.color u)
  old : S.recorded ⊆ R.recorded
  link : ∀ a : Nat → Nat, ∀ q : Nat → Bool,
    (∀ e ∈ R.recorded, a e.u = a e.v → q e.u = q e.v) → a u = a v → q u = q v

theorem Merge.swap (m : Merge S R u v) : Merge S R v u :=
  ⟨Ne.symm m.distinct,fun x y => (m.same x y).trans (by grind),m.old,
    fun a q closed eq => (m.link a q closed eq.symm).symm⟩

theorem Merge.persists (m : Merge S R u v) (hx : marked X S.color w) :
    marked X R.color w := by
  obtain ⟨x,mem,eq⟩ := hx
  exact ⟨x,mem,(m.same x w).mpr (.inl eq)⟩

theorem Compatible.lift (old : Compatible X c a) (change : Nat → Nat)
    (fixed : ∀ v ∈ X, change v = v) : Compatible X c (change ∘ a) := by
  constructor
  · intro x hx
    obtain ⟨mem,eq⟩ := old.inPlace _ hx
    simpa only [Function.comp_apply,fixed _ mem] using And.intro mem eq
  · exact fun x y no eq => congrArg change (old.unified x y no eq)

theorem Anchors.start (X : List Nat) : Anchors X initial id := by
  refine ⟨fun _ _ => rfl,fun _ => rfl,⟨?_,fun _ _ _ h => h⟩,fun _ _ _ => rfl⟩
  intro v hv
  obtain ⟨w,mem,eq⟩ := hv
  change w = v at eq
  exact ⟨eq ▸ mem,rfl⟩

theorem Merge.conserve (m : Merge S R u v) (h : Anchors X S a)
    (left : marked X S.color u) (right : marked X S.color v) :
    Anchors X R a := by
  have hit (w : Nat) (yes : marked X R.color w) : marked X S.color w := by
    obtain ⟨x,mem,eq⟩ := yes
    rcases (m.same x w).mp eq with e|⟨_,e⟩|⟨_,e⟩
    · exact ⟨x,mem,e⟩
    · exact right.along e.symm
    · exact left.along e.symm
  have keep (w) := (m.same (a w) w).mpr (Or.inl (h.localTo w))
  refine ⟨h.fixed,keep,⟨fun w hw => ⟨(h.current.inPlace _ (hit w hw)).1,keep w⟩,?_⟩,
    fun q closed => h.paths q (fun e he => closed e (m.old he))⟩
  intro x y no eq
  rcases (m.same x y).mp eq with e|⟨e,_⟩|⟨e,_⟩
  · exact h.current.unified _ _ (fun yes => no (m.persists yes)) e
  · exact False.elim (no (m.persists (left.along e.symm)))
  · exact False.elim (no (m.persists (right.along e.symm)))

end KMST.Boost.Predicted
