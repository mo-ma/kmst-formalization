import KMST.Growth.Dual

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The minimal comparison subtree can be handled using Boolean cuts
only. Toggling a cut that misses all terminals cannot repair the loss
of an essential edge. This supplies the two-boundary estimate. -/
namespace KMST.Growth

def Connects (r : Nat) (T : Nat → Prop) (es : List Edge) : Prop :=
  ∀ f : Nat → Bool, (∀ e ∈ es, f e.u = f e.v) → ∀ v, T v → f v = f r

def Minimal (r : Nat) (T : Nat → Prop) (es : List Edge) : Prop :=
  Connects r T es ∧ ∀ l : List Edge, l.Sublist es → Connects r T l → es.length ≤ l.length

theorem thin {r : Nat} {T : Nat → Prop} {es : List Edge} (cover : Connects r T es) :
    ∃ p q, es.Perm (p ++ q) ∧ Minimal r T p := by
  have aux (n : Nat) (xs : List Edge) (small : xs.length ≤ n) (h : Connects r T xs) :
      ∃ p, p.Sublist xs ∧ Minimal r T p := by
    induction n generalizing xs with
    | zero => exact ⟨xs,List.Sublist.refl _,h,fun _ _ _ => by omega⟩
    | succ n ih =>
      by_cases shorter : ∃ l, l.Sublist xs ∧ Connects r T l ∧ l.length < xs.length
      · obtain ⟨l,sub,hl,lt⟩ := shorter
        obtain ⟨p,hs,hp⟩ := ih l (by omega) hl
        exact ⟨p,hs.trans sub,hp⟩
      · refine ⟨xs,List.Sublist.refl _,h,?_⟩
        intro l sub hl
        exact Nat.le_of_not_lt (fun lt => shorter ⟨l,sub,hl,lt⟩)
  obtain ⟨p,hp,minimal⟩ := aux es.length es (Nat.le_refl _) cover
  obtain ⟨q,hq⟩ := hp.exists_perm_append
  exact ⟨p,q,hq,minimal⟩

def boundary (s : Site) (es : List Edge) := es.countP fun e => crosses e s

theorem boundary_pos {s : Site} {es : List Edge} :
    0 < boundary s es ↔ ∃ e ∈ es, s.side e.u ≠ s.side e.v := by
  simp [boundary,List.countP_pos_iff,crosses]

theorem Connects.cross {r : Nat} {T : Nat → Prop} {es : List Edge}
    (h : Connects r T es) {s : Site} {v : Nat} (hv : T v) (diff : s.side v ≠ s.side r) :
    0 < boundary s es := by
  apply boundary_pos.mpr
  apply Classical.byContradiction
  intro no
  exact diff (h s.side (fun e he => Classical.byContradiction
    (fun hn => no ⟨e,he,hn⟩)) v hv)

theorem Minimal.twice {r : Nat} {T : Nat → Prop} {es : List Edge}
    (minimal : Minimal r T es) {s : Site} (away : ∀ v, T v → s.side v = s.side r)
    (hit : 0 < boundary s es) : 2 ≤ boundary s es := by
  obtain ⟨e,he,cut⟩ := boundary_pos.mp hit
  obtain ⟨l,u,rfl⟩ := List.append_of_mem he
  by_cases second : 0 < boundary s (l ++ u)
  · have one : crosses e s = true := decide_eq_true cut
    simp only [boundary,List.countP_append,List.countP_cons,one,if_true] at second ⊢
    omega
  have closed : ∀ a ∈ l ++ u, s.side a.u = s.side a.v := by
    intro a ha
    exact Classical.byContradiction (fun hn => second (boundary_pos.mpr ⟨a,ha,hn⟩))
  have shorter : Connects r T (l ++ u) := by
    intro f agree v hv
    by_cases hf : f e.u = f e.v
    · apply minimal.1 f _ v hv
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact agree _ (List.mem_append_left _ ha)
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact hf
        · exact agree _ (List.mem_append_right _ ha)
    let g := fun w => f w ^^ s.side w
    have ge : g e.u = g e.v := by
      unfold g
      cases h₁ : f e.u <;> cases h₂ : f e.v <;>
        cases h₃ : s.side e.u <;> cases h₄ : s.side e.v <;> simp_all
    have ok : ∀ a ∈ l ++ u, g a.u = g a.v := by
      intro a ha
      unfold g
      rw [agree _ ha,closed _ ha]
    have gh : g v = g r := by
      apply minimal.1 g _ v hv
      intro a ha
      rcases List.mem_append.mp ha with ha | ha
      · exact ok _ (List.mem_append_left _ ha)
      · rcases List.mem_cons.mp ha with rfl | ha
        · exact ge
        · exact ok _ (List.mem_append_right _ ha)
    unfold g at gh
    rw [away v hv] at gh
    cases h₁ : f v <;> cases h₂ : f r <;> cases h₃ : s.side r <;> simp_all
  have le := minimal.2 _ ((List.Sublist.cons e (List.Sublist.refl u)).append_left l) shorter
  simp at le
  omega

end KMST.Growth
