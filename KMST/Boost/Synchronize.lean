import KMST.Boost.Increase

namespace KMST.Boost.Sync
open Growth Flow Augment
set_option autoImplicit false

local instance : Tuning := numerical
variable {i j : Input} {t u t' u' T U : Trace} {v a b d : Rat} {ss zs : List Site}
  {A X : List Nat} {S P : Nat → Bool} {w : Nat} {c q : Site} {n m : Nat}

theorem retained_eq (i : Input) (X : List Nat) (t : Trace) :
    mass t (retained i X) =
      mass t (meets i i.fixed) + mass t (spent (i.fixed++X) (fun _ => true)) := by
  induction t with
  | nil => simp only [mass,total];grind
  | cons x t ih =>
    obtain ⟨q,d⟩ := x
    rw [mass_cons,mass_cons,mass_cons]
    have nr : i.fixed.any q.side = false → nonroot i q = true := by
      intro no
      have := List.any_eq_false.mp no i.root List.mem_cons_self
      simp [nonroot,Bool.eq_false_iff.mpr this]
    simp only [retained,discount,mandatory,meets,spent,List.any_append] at *
    by_cases hit : i.fixed.any q.side = true
    · simp [hit];grind
    · have no := Bool.eq_false_iff.mpr hit
      simp [no,nr no];grind

theorem Dominance.bound (h : Dominance i j v t u) (p : Pairing i j v)
    (nn : 0 ≤ mass t (meets i i.fixed)) (X : List Nat) :
    mass u (retained j X) ≤ (1+v)*mass t (retained i X) := by
  have := Rat.mul_nonneg p.nn nn
  have fix := h.fixed
  have pay := h.charges (fun _ => true) (by intro e he reach;rfl)
    (i.fixed++X) (List.subset_append_left _ _)
  rw [retained_eq,retained_eq]
  rw [p.fixed] at fix ⊢
  grind

theorem sync (fuel : Nat) (room : n+m ≤ fuel) (p : Pairing i j v)
    (l : Path i n t T) (r : Path j m u U) (dom : Dominance i j v t u)
    (nn : 0 ≤ mass t (meets i i.fixed)) (X : List Nat) :
    mass U (retained j X) ≤ (1+v)*mass T (retained i X) := by
  have stop {t u U : Trace} {m : Nat} (q : Path j m u U) (h : Dominance i j v t u)
      (fin : Flow.Finished i t) (nn : 0 ≤ mass t (meets i i.fixed)) :
      mass U (retained j X) ≤ (1+v)*mass t (retained i X) := by
    have done : Flow.Finished j u := by
      intro S cl w hw
      rw [p.root]
      exact fin S (h.closed p cl) w (by rwa [← p.vertices])
    rw [← q.after_finish done]
    exact h.bound p nn X
  induction fuel generalizing n m t u T U with
  | zero =>
    have eq : n = 0 := by omega
    subst n
    cases l with
    | done fin => exact stop r dom fin nn
  | succ fuel ih =>
    cases l with
    | done fin => exact stop r dom fin nn
    | @step n t t' T ss d left eq tail =>
      have nn' : 0 ≤ mass t' (meets i i.fixed) := by
        rw [← eq]
        exact Rat.le_trans nn (mass_grows _ _ left.nonneg _)
      by_cases dz : d = 0
      · subst d
        have matchT := (empty_step _ _).trans eq
        exact ih (by omega) tail r (dom.change matchT (Equal.refl _)) nn'
      cases r with
      | done fin =>
        have grow := path_grows (.step left eq tail) (retained i X)
        exact Rat.le_trans (dom.bound p nn X) (Rat.mul_le_mul_of_nonneg_left grow (Rat.le_of_lt p.pos))
      | @step m u u' U zs a right eq' rest =>
        by_cases az : a = 0
        · subst a
          have matchU := (empty_step _ _).trans eq'
          exact ih (by omega) (.step left eq tail) rest (dom.change (Equal.refl _) matchU) nn
        have dl : Burst i t ss d := ⟨left,by have := left.nonneg;grind⟩
        have ar : Burst j u zs a := ⟨right,by have := right.nonneg;grind⟩
        by_cases le : d ≤ a
        · have cut := right.suffix left.nonneg le
          have after := (split_step u zs d a).trans eq'
          have next := (dom.advance p dl ar left.nonneg Rat.le_refl le).change eq (Equal.refl _)
          exact ih (by omega) tail (.step cut after rest) next nn'
        · have cut := left.suffix right.nonneg (by grind)
          have after := (split_step t ss a d).trans eq
          have next := (dom.advance p dl ar right.nonneg (by grind) Rat.le_refl).change
            (Equal.refl _) eq'
          exact ih (by omega) (.step cut after tail) rest next
            (Rat.le_trans nn (mass_grows _ _ right.nonneg _))

end KMST.Boost.Sync
