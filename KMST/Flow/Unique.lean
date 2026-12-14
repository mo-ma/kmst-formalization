import KMST.Flow.Block

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Equal initial heights and payer totals force identical active
components and owners until the next event in either history. -/
namespace KMST.Flow
open Growth

variable {i : Input} {t u w v : Trace} {ss zs : List Site} {d a : Rat} {c e : Site}

def select (i : Input) (t : Trace) (S : Nat → Bool) :=
  (priority i).find? (fun v => S v && decide (v ∈ i.fixed ∨ mass t (owner i v) < i.price))

theorem selection (fst : FirstIn i t c) (yes : Available i t c.owner) :
    select i t c.side = some c.owner := by
  obtain ⟨l,r,eq,no⟩ := fst
  apply List.find?_eq_some_iff_append.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨c.own,decide_eq_true yes⟩,l,r,eq,?_⟩
  intro a ha
  have aux (q : Bool) : (¬q = true) → (!q) = true := by cases q <;> simp
  apply aux
  intro h
  obtain ⟨hit,ok⟩ := Bool.and_eq_true_iff.mp h
  have ho := of_decide_eq_true ok
  exact no a ha hit ho

theorem Block.member (b : Block i t ss d) (pos : 0 < d)
    (other : Block i u zs a) (apos : 0 < a) (same : Equal t u)
    (hc : c ∈ ss) : c ∈ zs := by
  have source := b.source pos hc
  obtain ⟨e,he,hit⟩ := other.cover c.owner (b.index c hc)
    ((same.available _ _).mp source)
  have fwd := b.joined c hc e.side ((same.closed _ _).mpr (other.sealed apos he))
  have rev := other.joined e he c.side ((same.closed _ _).mp (b.sealed pos hc))
  have center := (rev _ hit).symm.trans c.own
  have sides : c.side = e.side := by
    funext v
    exact Bool.eq_iff_iff.mpr
      ⟨fun h => (fwd _ h).trans hit,fun h => (rev _ h).trans center⟩
  have pick := selection (b.first c hc) source
  have sel := selection (other.first e he) (other.source apos he)
  have choose : select i t c.side = select i u e.side := by
    rw [sides]
    unfold select
    apply Param.find_congr
    intro x _
    rw [same _]
  have owners : c.owner = e.owner := Option.some.inj (pick.symm.trans (choose.trans sel))
  have eq : c = e := by cases c;cases e;congr
  exact eq.symm ▸ he

theorem Block.agree (b : Block i t ss d) (pos : 0 < d)
    (other : Block i u zs a) (apos : 0 < a) (same : Equal t u) : ss.Perm zs := by
  classical
  apply List.perm_iff_count.mpr
  intro site
  have iff : site ∈ ss ↔ site ∈ zs :=
    ⟨b.member pos other apos same,other.member apos b pos same.symm⟩
  simp only [b.distinct.count,other.distinct.count,iff]

theorem Finished.no_change (fin : Finished i t) (b : Block i t ss d) :
    Equal t (extend t ss d) := by
  by_cases hd : d = 0
  · subst d;exact empty_step _ _
  have pos : 0 < d := by have := b.nonneg;grind
  obtain ⟨c,hc,v,hv,out⟩ := b.proper
  have same := fin _ (b.sealed pos hc)
  have inside := (same v hv).trans ((same c.owner (b.index _ hc)).symm.trans c.own)
  rw [out] at inside
  contradiction

/-- The relation after a phase allows splitting one duration into two
parts while preserving every test mass. -/
inductive Path (i : Input) : Nat → Trace → Trace → Prop where
  | done {t : Trace} (finished : Finished i t) : Path i 0 t t
  | step {n : Nat} {t u v : Trace} {ss : List Site} {d : Rat}
      (block : Block i t ss d) (same : Equal (extend t ss d) u)
      (rest : Path i n u v) : Path i (n+1) t v

variable {n m : Nat}

theorem Path.after_finish (p : Path i n t v) (fin : Finished i t) : Equal t v := by
  induction p with
  | done => exact Equal.refl _
  | @step _ t u v ss d block eq rest ih =>
    have next := (eq.finished i).mp (fin.later ss block.nonneg)
    exact (fin.no_change block).trans (eq.trans (ih next))

theorem unique_aux (fuel : Nat) (enough : n+m ≤ fuel) (p : Path i n t v)
    (q : Path i m u w) (same : Equal t u) : Equal v w := by
  induction fuel generalizing n m t v u w with
  | zero =>
    have nn : n = 0 := by omega
    subst n
    cases p with
    | done fin => exact same.trans (q.after_finish ((same.finished _).mp fin))
  | succ fuel ih =>
    cases p with
    | done fin => exact same.trans (q.after_finish ((same.finished _).mp fin))
    | @step n t t' v ss d left eq tail =>
      by_cases dz : d = 0
      · subst d
        exact ih (by omega) tail q (((empty_step _ _).trans eq).symm.trans same)
      cases q with
      | done fin =>
        have fin' := (same.finished i).mpr fin
        exact ((fin'.no_change left).trans (eq.trans
          (tail.after_finish ((eq.finished _).mp (fin'.later _ left.nonneg))))).symm.trans same
      | @step m u u' w zs a right eq' rest =>
        by_cases az : a = 0
        · subst a
          exact ih (by omega) (.step left eq tail) rest
            (same.trans ((empty_step _ _).trans eq'))
        have dp : 0 < d := by have := left.nonneg;grind
        have ap : 0 < a := by have := right.nonneg;grind
        have perm := left.agree dp right ap same
        by_cases le : d ≤ a
        · have cut := right.suffix (Rat.le_of_lt dp) le
          have after := (split_step u zs d a).trans eq'
          exact ih (by omega) tail (.step cut after rest) (eq.symm.trans (same.advance perm d))
        · have cut := left.suffix (Rat.le_of_lt ap) (by grind)
          have after := (split_step t ss a d).trans eq
          exact ih (by omega) (.step cut after tail) rest ((same.advance perm a).trans eq')

theorem Path.unique (p : Path i n t v) (q : Path i m u w) (same : Equal t u) :
    Equal v w := unique_aux (n+m) (Nat.le_refl _) p q same

end KMST.Flow
