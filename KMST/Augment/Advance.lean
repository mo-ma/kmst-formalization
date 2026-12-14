import KMST.Augment.Match

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Counting by an injection between active components. No arithmetic
over a set of functions is used by the execution. -/
namespace KMST.Augment
open Growth Flow

variable {i j : Input} {t u : Trace} {X : List Nat} {v : Nat}
  {ss zs : List Site} {d a : Rat} {p q : Test}

theorem inject_length {xs ys : List Site} (rel : Site → Site → Prop) (nd : xs.Nodup)
    (matchTo : ∀ b ∈ xs, ∃ c ∈ ys, rel b c)
    (one : ∀ b ∈ xs, ∀ w ∈ xs, ∀ c, rel b c → rel w c → b = w) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons b xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨c,hc,bc⟩ := matchTo b List.mem_cons_self
    obtain ⟨l,r,rfl⟩ := List.append_of_mem hc
    have map : ∀ w ∈ xs, ∃ c ∈ l ++ r, rel w c := by
      intro w hw
      obtain ⟨z,hz,wz⟩ := matchTo _ (List.mem_cons_of_mem _ hw)
      refine ⟨z,?_,wz⟩
      rcases List.mem_append.mp hz with h|h
      · exact List.mem_append_left _ h
      rcases List.mem_cons.mp h with rfl|h
      · have eq := one _ List.mem_cons_self _ (List.mem_cons_of_mem _ hw) _ bc wz
        exact False.elim (fresh (eq ▸ hw))
      · exact List.mem_append_right _ h
    have bound := ih tail map (fun _ hx _ hy =>
      one _ (List.mem_cons_of_mem _ hx) _ (List.mem_cons_of_mem _ hy))
    simp only [List.length_append,List.length_cons] at *
    omega

theorem inject_rate (rel : Site → Site → Prop) (nd : ss.Nodup)
    (matchTo : ∀ b ∈ ss, p b = true → ∃ c ∈ zs, q c = true ∧ rel b c)
    (one : ∀ b ∈ ss, ∀ w ∈ ss, ∀ c, rel b c → rel w c → b = w) : rate ss p ≤ rate zs q := by
  rw [rate_eq,rate_eq,List.countP_eq_length_filter,List.countP_eq_length_filter]
  apply Rat.natCast_le_natCast.mpr
  apply inject_length rel (nd.sublist List.filter_sublist)
  · intro b hb
    obtain ⟨c,hc,yes,hit⟩ := matchTo b (List.mem_filter.mp hb).1 (List.mem_filter.mp hb).2
    exact ⟨_,List.mem_filter.mpr ⟨hc,yes⟩,hit⟩
  · exact fun _ hx _ hy => one _ (List.mem_filter.mp hx).1 _ (List.mem_filter.mp hy).1

theorem same_rate (lhs : ss.Nodup) (rhs : zs.Nodup)
    (forward : ∀ c ∈ ss, p c = true → c ∈ zs ∧ q c = true)
    (back : ∀ c ∈ zs, q c = true → c ∈ ss ∧ p c = true) :
    rate ss p = rate zs q := by
  have le {ss zs : List Site} {p q : Test} (nd : ss.Nodup)
      (sub : ∀ c ∈ ss, p c = true → c ∈ zs ∧ q c = true) : rate ss p ≤ rate zs q := by
    apply inject_rate Eq nd
    · exact fun c hc yes => ⟨c,(sub c hc yes).1,(sub c hc yes).2,rfl⟩
    · exact fun _ _ _ _ _ h k => h.trans k.symm
  exact Rat.le_antisymm (le lhs forward) (le rhs back)

theorem Dominates.free_rate (dom : Dominates i j t u) (h : Extension i j X)
    (l : Burst i t ss d) (r : Burst j u zs a) (fr : Free j u v)
    (test : ∀ c : Site, p c = true → c.side v = true) : rate ss p = rate zs p := by
  apply same_rate l.distinct r.distinct
  · exact fun _ hc yes => ⟨dom.ordinary h l r fr hc (test _ yes),yes⟩
  · exact fun _ hb yes => ⟨dom.augmented h l r fr hb (test _ yes),yes⟩

theorem Dominates.height_rate (dom : Dominates i j t u) (h : Extension i j X)
    (l : Burst i t ss d) (r : Burst j u zs a) (v : Nat) :
    rate ss (contains v) ≤ rate zs (contains v) := by
  by_cases fr : Free j u v
  · rw [dom.free_rate h l r fr (p := contains v) (fun _ hit => hit)]
    exact Rat.le_refl
  have yes : ∃ b ∈ zs, b.side v = true := by
    apply Classical.byContradiction
    intro no
    exact fr (r.missing (by rw [h.fixed,h.vertices];exact h.valid)
      (fun b hb => Bool.eq_false_iff.mpr (fun hit => no ⟨_,hb,hit⟩)))
  obtain ⟨b,hb,bv⟩ := yes
  apply inject_rate (fun c _ => c.side v = true) l.distinct
  · exact fun _ _ hv => ⟨_,hb,bv,hv⟩
  · exact fun _ hc _ hw _ => l.unique hc hw

theorem Dominates.advance (dom : Dominates i j t u) (h : Extension i j X)
    (l : Burst i t ss d) (r : Burst j u zs a) {b : Rat} (nn : 0 ≤ b) :
    Dominates i j (extend t ss b) (extend u zs b) := by
  constructor
  · intro v hv
    exact Rat.le_trans (dom.nonneg _ hv) (mass_grows t ss nn _)
  · intro v hv
    have bound := Rat.mul_le_mul_of_nonneg_left (dom.height_rate h l r v) nn
    have old := dom.le _ hv
    simp only [height,mass_extend] at *
    grind
  · intro v hv free
    have fr := free.before nn
    obtain ⟨he,paid⟩ := dom.same _ hv fr
    have own : owner i v = owner j v := by funext c;simp [owner,nonroot,h.root]
    have pr := dom.free_rate h l r fr (p := owner i v) (by
      intro c hc
      have eq : c.owner = v := eq_of_beq (Bool.and_eq_true_iff.mp hc).2
      rw [← eq];exact c.own)
    have rate := dom.free_rate h l r fr (p := contains v) (fun _ hit => hit)
    simp only [height,mass_extend] at he ⊢
    rw [he,paid,rate,pr,own]
    exact ⟨rfl,rfl⟩

end KMST.Augment
