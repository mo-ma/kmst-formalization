import KMST.Boost.Anchors

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable {X : List Nat} {a b c : Nat → Nat} {u v w : Nat}
    {S R : State} {i : Input}

theorem Merge.attach (m : Merge S R u v) (h : Anchors X S a) (free : ¬marked X S.color v) :
    ∃ d : Nat → Nat, (∀ p ∈ X, d p = p) ∧ Anchors X R (d ∘ a) := by
  classical
  let d x := if S.color x = S.color v then a u else x
  let g := d ∘ a
  have stable (p) (hp : p ∈ X) : d p = p :=
    if_neg (fun e => free ⟨p,hp,e⟩)
  have eq (w) : g w = if S.color w = S.color v then a u else a w := by
    simp only [g,Function.comp_apply,d,h.localTo]
  have left : g u = a u := by rw [eq,if_neg m.distinct]
  have right : g v = a u := by rw [eq,if_pos rfl]
  have loc (w) : R.color (g w) = R.color w := by
    rw [eq]
    split
    · rename_i he
      exact (m.same _ _).mpr (.inr (.inl ⟨h.localTo _,he⟩))
    · exact (m.same _ _).mpr (.inl (h.localTo _))
  refine ⟨d,stable,fun x hx => by rw [Function.comp_apply,h.fixed _ hx,stable _ hx],
    loc,⟨?_,?_⟩,?_⟩
  · intro w hw
    refine ⟨?_,loc w⟩
    change g w ∈ X
    obtain ⟨p,hp,same⟩ := hw
    rcases (m.same p w).mp same with e|⟨e,l⟩|⟨e,_⟩
    · have mem := (h.current.inPlace w ⟨p,hp,e⟩).1
      change d (a w) ∈ X
      rw [stable _ mem]
      exact mem
    · rw [eq,if_pos l]
      exact (h.current.inPlace u ⟨p,hp,e⟩).1
    · exact False.elim (free ⟨p,hp,e⟩)
  · intro x y absent same
    have no : ¬marked X S.color x := fun hit => absent (m.persists hit)
    change g x = g y
    rcases (m.same x y).mp same with e|⟨e,l⟩|⟨e,l⟩
    · exact congrArg d (h.current.unified _ _ no e)
    · rw [eq y,if_pos l,← left]
      exact congrArg d (h.current.unified _ _ no e)
    · have blank : ¬marked X S.color u := fun hit =>
        absent ((m.persists hit).along ((m.same _ _).mpr (.inr (.inl ⟨rfl,e⟩))))
      rw [eq x,if_pos e,← left]
      exact congrArg d (h.current.unified _ _ blank l.symm)
  · intro q closed w
    have old := h.paths q (fun e he same => closed e (m.old he) (congrArg d same))
    change q w = q (g w)
    rw [eq]
    split
    · rename_i same
      have link := m.link g q closed (left.trans right.symm)
      exact (old w).trans ((congrArg q (h.current.unified v w free same.symm).symm).trans
        ((old v).symm.trans (link.symm.trans (old u))))
    · exact old w

theorem Merge.advance (m : Merge S R u v) (h : Anchors X S a) :
    ∃ d : Nat → Nat, (∀ p ∈ X, d p = p) ∧ Anchors X R (d ∘ a) := by
  by_cases right : marked X S.color v
  · by_cases left : marked X S.color u
    · exact ⟨id,fun _ _ => rfl,m.conserve h left right⟩
    · exact m.swap.attach h left
  · exact m.attach h right

end KMST.Boost.Predicted
