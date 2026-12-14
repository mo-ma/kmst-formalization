import KMST.Augment.Advance
import KMST.Growth.Pricing

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Synchronize by splitting the longer interval. At every positive
step the augmented nonroot count injects into the undiscounted ordinary
count. This also covers ties and simultaneous zero-duration events. -/
namespace KMST.Augment
open Growth Flow

def retained (i : Input) (X : List Nat) : Test := fun c => nonroot i c && !(discount i X c)

variable {i j : Input} {t u v w : Trace} {X : List Nat}
  {ss zs : List Site} {d a : Rat} {m n : Nat}

theorem Dominates.rate_bound (dom : Dominates i j t u) (h : Extension i j X)
    (l : Burst i t ss d) (r : Burst j u zs a) :
    rate zs (nonroot j) ≤ rate ss (retained i X) := by
  apply inject_rate (fun b c => b.side c.owner = true) r.distinct
  · intro b hb nr
    have away : b.side i.root = false := by simpa [nonroot,h.root] using nr
    by_cases fixed : mandatory i b = true
    · obtain ⟨x,hx,hit⟩ := List.any_eq_true.mp fixed
      obtain ⟨c,hc,yes⟩ := l.cover x (h.valid hx) (Or.inl hx)
      have inside := dom.inside h l r hc hb yes hit
      have no : c.side i.root = false := Bool.eq_false_iff.mpr (fun root => by
        have := inside _ root;rw [away] at this;contradiction)
      have yes' : mandatory i c = true := List.any_eq_true.mpr ⟨_,hx,yes⟩
      exact ⟨_,hc,by simp [retained,discount,nonroot,yes',no],inside _ c.own⟩
    · have free (x : Nat) (hit : b.side x = true) : Free j u x := by
        refine ⟨_,r.sealed r.pos hb,hit,?_⟩
        rw [h.fixed]
        exact fun w hw => Bool.eq_false_iff.mpr
          (fun yes => fixed (List.any_eq_true.mpr ⟨_,hw,yes⟩))
      have none : X.any b.side = false :=
        List.any_eq_false.mpr (fun x hx yes => dom.noLink h (free x yes) hx)
      have old := dom.augmented h l r (free _ b.own) hb b.own
      exact ⟨_,old,by simp [retained,discount,nonroot,away,none],b.own⟩
  · exact fun _ hb _ hc _ => r.unique hb hc

theorem path_grows (p : Path i n t v) (P : Test) : mass t P ≤ mass v P := by
  induction p with
  | done => exact Rat.le_refl
  | step b eq _ ih =>
    exact Rat.le_trans (mass_grows _ _ b.nonneg _) (by rw [eq P];exact ih)

theorem synchronize (fuel : Nat) (room : n+m ≤ fuel) (h : Extension i j X)
    (p : Path i n t v) (q : Path j m u w) (dom : Dominates i j t u) :
    mass w (nonroot j) - mass u (nonroot j) ≤
      mass v (retained i X) - mass t (retained i X) := by
  have stop {t u w : Trace} {m : Nat} (q : Path j m u w) (dom : Dominates i j t u)
      (fin : Finished i t) : mass w (nonroot j) = mass u (nonroot j) := by
    have done : Finished j u := by
      intro S closed x hx
      rw [h.root]
      exact fin _ (dom.closed h closed) x (h.vertices ▸ hx)
    exact (q.after_finish done _).symm
  induction fuel generalizing n m t u v w with
  | zero =>
    have eq : n = 0 := by omega
    subst n
    cases p with
    | done fin => rw [stop q dom fin];grind
  | succ fuel ih =>
    cases p with
    | done fin => rw [stop q dom fin];grind
    | @step n t t' v ss d left eq tail =>
      by_cases dz : d = 0
      · subst d
        have matchT := (empty_step _ _).trans eq
        have nd := dom.change matchT (Equal.refl _)
        rw [matchT (retained i X)]
        exact ih (by omega) tail q nd
      cases q with
      | done fin =>
        have := path_grows (.step left eq tail) (retained i X)
        grind
      | @step m u u' w zs a right eq' rest =>
        by_cases az : a = 0
        · subst a
          have matchU := (empty_step _ _).trans eq'
          rw [matchU (nonroot j)]
          exact ih (by omega) (.step left eq tail) rest (dom.change (Equal.refl _) matchU)
        have dl : Burst i t ss d := ⟨left,by have := left.nonneg;grind⟩
        have ar : Burst j u zs a := ⟨right,by have := right.nonneg;grind⟩
        have rate := dom.rate_bound h dl ar
        by_cases le : d ≤ a
        · have cut := right.suffix left.nonneg le
          have after := (split_step u zs d a).trans eq'
          have next := (dom.advance h dl ar left.nonneg).change eq (Equal.refl _)
          have recB := ih (by omega) tail (.step cut after rest) next
          rw [← eq (retained i X),mass_extend,mass_extend] at recB
          have := Rat.mul_le_mul_of_nonneg_left rate left.nonneg
          grind
        · have cut := left.suffix right.nonneg (by grind)
          have after := (split_step t ss a d).trans eq
          have next := (dom.advance h dl ar right.nonneg).change (Equal.refl _) eq'
          have recB := ih (by omega) (.step cut after tail) rest next
          rw [← eq' (nonroot j),mass_extend,mass_extend] at recB
          have := Rat.mul_le_mul_of_nonneg_left rate right.nonneg
          grind

theorem split_discount (i : Input) (X : List Nat) (t : Trace) :
    mass t (retained i X) + mass t (discount i X) = mass t (nonroot i) := by
  induction t with
  | nil => simp [mass,total,Rat.zero_add]
  | cons pair t ih =>
    obtain ⟨c,d⟩ := pair
    rw [mass_cons,mass_cons,mass_cons]
    have yes : discount i X c = true → nonroot i c = true := by
      intro disc
      have no : mandatory i c = false := by
        have := (Bool.and_eq_true_iff.mp disc).1
        simpa using this
      have out := List.any_eq_false.mp no _ (show i.root ∈ i.fixed from List.mem_cons_self)
      simp [nonroot,out]
    change (if nonroot i c && !discount i X c then d else 0) + _ + _ = _
    by_cases hit : discount i X c = true
    · simp [hit,yes hit];grind
    · simp [hit];grind

theorem ordinary_path (conn : Connected i.G) : ∃ n, Path i n [] (run i).trace := by
  let f := Search.Form.constant i.price
  have hz : 0 ≤ f.eval 0 := by simp [f,i.priceNonneg]
  have eq : Param.point i f 0 = i := by
    unfold Param.point
    simp [f,i.priceNonneg]
  obtain ⟨m,_,path⟩ := (Param.Limiting.self i hz).path conn
  have same : Param.limitTrace i f 0 0 = (run i).trace := by
    have hx := congrArg State.trace (Param.at_sample i hz)
    rw [eq] at hx
    exact hx
  rw [same,eq] at path
  exact ⟨m,path⟩

theorem lower_bound (h : Extension i j X) (conn : Connected i.G) (aug : Connected j.G)
    (k : Nat) :
    lower j (run j).trace k ≤ lower i (run i).trace k - mass (run i).trace (discount i X) := by
  obtain ⟨n,left⟩ := ordinary_path conn
  obtain ⟨m,right⟩ := ordinary_path aug
  have start : Dominates i j [] [] :=
    ⟨fun _ _ => Rat.le_refl,fun _ _ => Rat.le_refl,fun _ _ _ => ⟨rfl,rfl⟩⟩
  have le := synchronize (n+m) (Nat.le_refl _) h left right start
  have nil (p : Test) : mass [] p = 0 := rfl
  rw [nil,nil] at le
  have := split_discount i X (run i).trace
  unfold lower
  rw [h.price,h.size];grind

end KMST.Augment
