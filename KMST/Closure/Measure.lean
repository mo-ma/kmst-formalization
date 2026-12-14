import KMST.Closure.Laminar

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A disjoint union adds incidence imbalances. In a laminar list it
suffices to count the maximal members once, even with repeated entries. -/
namespace KMST.Closure
open Growth

variable {S A B : Mask} {G : Graph} {t : Tree} {cs : List Site}

def cup (cs : List Site) : Mask := fun v => cs.any (fun d => d.side v)

theorem cup_iff {v : Nat} : cup cs v = true ↔ ∃ c ∈ cs, c.side v = true :=
  List.any_eq_true

theorem count_union (h : Apart A B) {α : Type} (l : List α) (f : α → Nat) :
    l.countP (fun x => A (f x) || B (f x)) =
    l.countP (fun x => A (f x)) + l.countP (fun x => B (f x)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.countP_cons,ih]
    cases a : A (f x) <;> cases b : B (f x)
    · simp
    · simp; omega
    · simp; omega
    · exact False.elim (h _ a b)

theorem imbalance_union (h : Apart A B) (t : Tree) :
    imbalanceAt t (fun v => A v || B v) = imbalanceAt t A + imbalanceAt t B := by
  have vertices : t.vertices.countP (fun v => A v || B v) =
      t.vertices.countP A + t.vertices.countP B := count_union h _ id
  unfold imbalanceAt
  rw [vertices,count_union h _ Edge.u,count_union h _ Edge.v]
  simp only [Rat.natCast_add]
  grind

theorem imbalance_congr (tree : Unordered G t) (agree : ∀ v ∈ t.vertices, A v = B v) :
    imbalanceAt t A = imbalanceAt t B := by
  unfold imbalanceAt
  rw [List.countP_congr (l := t.edges) (p := fun e => A e.u) (q := fun e => B e.u)
      (fun e he => by simp only [agree _ (tree.ends e he).1]),
    List.countP_congr (l := t.edges) (p := fun e => A e.v) (q := fun e => B e.v)
      (fun e he => by simp only [agree _ (tree.ends e he).2]),
    List.countP_congr (p := A) (q := B) (l := t.vertices) (fun v hv => by rw [agree v hv])]

theorem imbalance_split (tree : Unordered G t) (S : Mask) :
    imbalanceAt t S + imbalanceAt t (outside S) = -2 := by
  have dis : Apart S (outside S) := by intro v hv; simp [outside,hv]
  rw [← imbalance_union dis]
  have all : (fun v => S v || outside S v) = fun _ => true := by
    funext v; simp [outside]
  rw [all]
  simp only [imbalanceAt,List.countP_true,← tree.count,Rat.natCast_add]
  grind

theorem Laminar.sublist {ds : List Site} (lam : Laminar cs) (sub : ds ⊆ cs) :
    Laminar ds := fun _ hc _ ha => lam _ (sub hc) _ (sub ha)

theorem union_nonneg (f : Mask → Rat) (base : 0 ≤ f (cup []))
    (add : ∀ {A B}, Apart A B → f (fun v => A v || B v) = f A + f B)
    (lam : Laminar cs) (good : ∀ d ∈ cs, 0 ≤ f d.side) : 0 ≤ f (cup cs) := by
  classical
  suffices aux : ∀ n : Nat, ∀ cs : List Site, cs.length ≤ n → Laminar cs →
      (∀ d ∈ cs, 0 ≤ f d.side) → 0 ≤ f (cup cs) from
    aux cs.length cs (Nat.le_refl _) lam good
  intro n
  induction n with
  | zero => intro cs len _ _; rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero len)]; exact base
  | succ n ih =>
    intro xs len lam good
    cases xs with
    | nil => exact base
    | cons c xs =>
      have size := Nat.le_of_succ_le_succ len
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp good
      have rest : Laminar xs := lam.sublist (by simp)
      by_cases nested : ∃ d ∈ xs, Sub c.side d.side
      · obtain ⟨d,hd,sub⟩ := nested
        have same : cup (c::xs) = cup xs := by
          funext v
          rw [Bool.eq_iff_iff,cup_iff,cup_iff]
          constructor
          · rintro ⟨a,ha,hv⟩
            rcases List.mem_cons.mp ha with rfl|ha
            · exact ⟨d,hd,sub _ hv⟩
            · exact ⟨_,ha,hv⟩
          · rintro ⟨a,ha,hv⟩
            exact ⟨_,List.mem_cons_of_mem _ ha,hv⟩
        rw [same]; exact ih xs size rest tail
      let ds := xs.filter (fun d => decide (Apart c.side d.side))
      have sub : ds ⊆ xs := List.filter_sublist.subset
      have apart : Apart c.side (cup ds) := by
        intro v hv hit
        obtain ⟨d,hd,inside⟩ := cup_iff.mp hit
        have h : Apart c.side d.side := of_decide_eq_true (List.mem_filter.mp hd).2
        exact h v hv inside
      have same : cup (c::xs) = fun v => c.side v || cup ds v := by
        funext v
        rw [Bool.eq_iff_iff,cup_iff,Bool.or_eq_true,cup_iff]
        constructor
        · rintro ⟨d,hd,hv⟩
          rcases List.mem_cons.mp hd with rfl|hd
          · exact Or.inl hv
          rcases lam c List.mem_cons_self d (List.mem_cons_of_mem _ hd) with h|h|h
          · exact False.elim (nested ⟨_,hd,h⟩)
          · exact Or.inl (h v hv)
          · exact Or.inr ⟨_,List.mem_filter.mpr ⟨hd,decide_eq_true h⟩,hv⟩
        · rintro (hit|⟨d,hd,hit⟩)
          · exact ⟨_,List.mem_cons_self,hit⟩
          · exact ⟨_,List.mem_cons_of_mem _ (sub hd),hit⟩
      have ih' := ih ds (Nat.le_trans (List.length_filter_le _ _) size) (rest.sublist sub)
        (fun d hd => tail d (sub hd))
      rw [same,add apart]
      grind

theorem imbalance_cup (lam : Laminar cs) (good : ∀ d ∈ cs, 0 ≤ imbalanceAt t d.side) :
    0 ≤ imbalanceAt t (cup cs) := by
  have empty : cup [] = (fun _ => false) := rfl
  apply union_nonneg _ _ (fun h => imbalance_union h _) lam good
  simp only [empty,imbalanceAt,List.countP_false];grind

end KMST.Closure
