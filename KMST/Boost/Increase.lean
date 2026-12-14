import KMST.Boost.Frozen

namespace KMST.Boost.Sync
open Growth Flow Augment
set_option autoImplicit false

local instance : Tuning := numerical
variable {i j : Input} {t u t' u' T U : Trace} {v a b d : Rat} {ss zs : List Site}
  {A X : List Nat} {S P : Nat → Bool} {w : Nat} {c q : Site} {n m : Nat}

def live (ss zs : List Site) (A : List Nat) (S : Nat → Bool) :=
  fun w => S w && !(frozen ss zs A S w)

theorem split_spent (r : Burst j u zs a) (cl : Closed j u S) (ss : List Site)
    (A : List Nat) (T : Trace) :
    mass T (spent A S) = mass T (spent A (frozen ss zs A S)) +
      mass T (spent A (live ss zs A S)) := by
  induction T with
  | nil => simp only [mass,total];grind
  | cons x T ih =>
    obtain ⟨q,d⟩ := x
    rw [mass_cons,mass_cons,mass_cons]
    unfold spent live at *
    cases hit : frozen ss zs A S q.owner with
    | true =>
      have yes := frozen_sub r cl hit
      simp [yes];grind
    | false => simp;grind

theorem Dominance.rate (h : Dominance i j v t u) (p : Pairing i j v)
    (l : Burst i t ss d) (r : Burst j u zs a) (cl : Closed j u S) (A : List Nat) :
    let use := spent A (live ss zs A S)
    Growth.rate zs use ≤ Growth.rate ss use := by
  intro use
  have active : Closed j u (live ss zs A S) :=
    inter cl (complement (frozen_closed r ss A S))
  apply inject_rate (fun q c => q.side c.owner = true) r.distinct
  · intro q hq yes
    obtain ⟨inside,no⟩ := Bool.and_eq_true_iff.mp yes
    have witness : ss.any (fun c => q.side c.owner) = true := by
      have hit := (Bool.and_eq_true_iff.mp inside).1
      have not := (Bool.and_eq_true_iff.mp inside).2
      cases eq : ss.any (fun c => q.side c.owner) with
      | true => rfl
      | false =>
        have mem : Sync.frozen ss zs A S q.owner = true :=
          List.any_eq_true.mpr ⟨q,List.mem_filter.mpr ⟨hq,
            Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨hit,no⟩,by simp [eq]⟩⟩,q.own⟩
        simp [mem] at not
    obtain ⟨c,hc,hit⟩ := List.any_eq_true.mp witness
    have inc := (r.joined q hq _ active _ hit).trans inside
    have none : A.any c.side = false := by
      apply List.any_eq_false.mpr
      intro w hw seen
      have meet := (l.joined c hc _ (h.closed p (r.sealed r.pos hq)) _ seen).trans hit
      have any : A.any q.side = true := List.any_eq_true.mpr ⟨w,hw,meet⟩
      simp [any] at no
    exact ⟨_,hc,Bool.and_eq_true_iff.mpr ⟨inc,by simp [none]⟩,hit⟩
  · exact fun _ hq _ hc _ => r.unique hq hc

theorem Dominance.advance (h : Dominance i j v t u) (p : Pairing i j v)
    (l : Burst i t ss d) (r : Burst j u zs a)
    (nn : 0 ≤ b) (bl : b ≤ d) (br : b ≤ a) :
    Dominance i j v (extend t ss b) (extend u zs b) := by
  refine ⟨h.low.advance l nn bl,h.high.advance r nn br,?_,?_,?_⟩
  · intro w hw
    have := Rat.mul_le_mul_of_nonneg_left (h.heights p l r w) nn
    have le := h.times w hw
    unfold height at *
    rw [mass_extend,mass_extend]
    grind
  · have := Rat.mul_le_mul_of_nonneg_left (h.compulsory p l r) nn
    have := h.fixed
    rw [mass_extend,mass_extend]
    grind
  · intro S cl A inc
    have old := closed_before _ _ nn cl
    let use := spent A (live ss zs A S)
    have good : mass (extend u zs b) use ≤ (1+v)*mass (extend t ss b) use := by
      have active : Closed j u (live ss zs A S) :=
        inter old (complement (frozen_closed r ss A S))
      have prior : mass u use ≤ (1+v)*mass t use := h.charges _ active _ inc
      have le : Growth.rate zs use ≤ Growth.rate ss use := h.rate p l r old A
      have step := Rat.mul_le_mul_of_nonneg_left le nn
      have more := Rat.mul_nonneg p.nn (Rat.mul_nonneg nn (rate_nonneg ss use))
      rw [mass_extend,mass_extend]
      grind
    rw [split_spent r old ss A (extend u zs b),split_spent r old ss A (extend t ss b)]
    have spentF := h.frozen p l r nn br inc S
    dsimp only at spentF
    unfold use at good
    grind

end KMST.Boost.Sync
