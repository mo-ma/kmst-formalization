import KMST.Closure.Measure

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Characterize the result of peeling by a least connected set.
A different stable result would leave an omitted region with negative
incidence imbalance, impossible for a union of stable laminar parts. -/
namespace KMST.Closure
open Growth

def mark (xs : List Nat) : Mask := fun v => decide (v ∈ xs)

@[simp] theorem mark_mem {xs : List Nat} {v : Nat} : mark xs v = true ↔ v ∈ xs :=
  by simp [mark]

def Avoids (c : Site) (xs : List Nat) := ∀ v ∈ xs, c.side v = false

structure Closed (F : Tree) (cs : List Site) (Z xs : List Nat) : Prop where
  joined : Joined F (mark xs)
  keep : Z ⊆ xs
  omitted : ∀ v ∈ F.vertices, v ∉ xs → ∃ c ∈ cs, c.side v = true ∧ Avoids c xs

variable {G : Graph} {F t : Tree} {cs : List Site} {Z xs : List Nat}

theorem marked_tree (tree : Unordered G F) (small : Unordered G t)
    (hv : t.vertices.Sublist F.vertices) (he : t.edges.Sublist F.edges) :
    Joined F (mark t.vertices) ∧ restrict F (mark t.vertices) = t := by
  have vv : t.vertices.filter (mark t.vertices) = t.vertices :=
    List.filter_eq_self.mpr (fun _ h => mark_mem.mpr h)
  have ee : t.edges.filter (internal (mark t.vertices)) = t.edges := by
    apply List.filter_eq_self.mpr
    intro e he
    exact Bool.and_eq_true_iff.mpr
      ⟨mark_mem.mpr (small.ends e he).1,mark_mem.mpr (small.ends e he).2⟩
  have verts := List.Sublist.filter (mark t.vertices) hv
  have eds := List.Sublist.filter (internal (mark t.vertices)) he
  rw [vv] at verts
  rw [ee] at eds
  have cap : (F.vertices.filter (mark t.vertices)).length ≤ t.vertices.length :=
    length_subset (tree.distinct.sublist List.filter_sublist)
      (fun _ h => mark_mem.mp (List.mem_filter.mp h).2)
  have vEq := verts.eq_of_length (Nat.le_antisymm verts.length_le cap)
  have pos : 0 < F.vertices.countP (mark t.vertices) := by
    rw [List.countP_eq_length_filter,← vEq]; have := small.count; omega
  have bound := tree.sparse _ pos
  rw [List.countP_eq_length_filter,List.countP_eq_length_filter,← vEq] at bound
  have eEq := eds.eq_of_length (Nat.le_antisymm eds.length_le (by have := small.count; omega))
  constructor
  · unfold Joined
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter,← vEq,← eEq,small.count]
    exact Nat.le_refl _
  · rw [restrict,← vEq,← eEq]

theorem closed (tree : Unordered G F) (ok : Pruning G cs Z F t) :
    Closed F cs Z t.vertices :=
  ⟨(marked_tree tree ok.tree ok.vertices ok.edges).1,ok.keep,ok.omitted⟩

theorem degree_pos (tree : Unordered G t) {S : Mask} {r v : Nat}
    (hr : r ∈ t.vertices) (hv : v ∈ t.vertices) (dif : S r ≠ S v) :
    0 < degree S t.edges := by
  apply Nat.pos_of_ne_zero
  intro zero
  apply dif
  apply tree.joined S _ _ hr _ hv
  intro e he
  exact Classical.byContradiction (fun ne => List.countP_eq_zero.mp zero e he (decide_eq_true ne))

theorem stable_imbalance (tree : Unordered G F) (ok : Pruning G cs Z F t)
    (fam : Family F cs) (ne : Z ≠ []) {c : Site} (mem : c ∈ cs) (safe : Avoids c Z) :
    0 ≤ imbalanceAt t c.side := by
  have id := degree_identity ok.tree (intersection tree ok.tree ok.vertices ok.edges (fam.2 c mem))
  cases eq : t.vertices.any c.side with
  | false =>
    have ge : (0 : Rat) ≤ (degree c.side t.edges : Rat) := Rat.natCast_nonneg
    rw [eq] at id; simp only [bit,Bool.false_eq_true,if_false] at id; grind
  | true =>
    obtain ⟨v,hv,hit⟩ := List.any_eq_true.mp eq
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil Z ne
    have pos : 0 < degree c.side t.edges :=
      degree_pos ok.tree hv (ok.keep hr) (by rw [hit,safe _ hr];decide)
    have no : degree c.side t.edges ≠ 1 := fun one =>
      ok.done c mem (removable_iff.mpr ⟨safe,one⟩)
    have bound : ((2 : Nat) : Rat) ≤ (degree c.side t.edges : Rat) :=
      Rat.natCast_le_natCast.mpr (by omega)
    rw [eq] at id; simp only [bit,if_true] at id; grind

theorem least (tree : Unordered G F) (ok : Pruning G cs Z F t)
    (fam : Family F cs) (ne : Z ≠ []) (other : Closed F cs Z xs) : t.vertices ⊆ xs := by
  classical
  let ds := cs.filter (fun d => decide (Avoids d xs))
  have sub : ds ⊆ cs := List.filter_sublist.subset
  have safe {d : Site} (h : d ∈ ds) : Avoids d xs :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have union : 0 ≤ imbalanceAt t (cup ds) := by
    apply imbalance_cup (fam.1.sublist sub)
    intro c hc
    exact stable_imbalance tree ok fam ne (sub hc) (fun v hv => safe hc v (other.keep hv))
  have eq : imbalanceAt t (cup ds) = imbalanceAt t (outside (mark xs)) := by
    apply imbalance_congr ok.tree
    intro v hv
    rw [Bool.eq_iff_iff,cup_iff]
    simp only [outside, Bool.not_eq_true',mark,decide_eq_false_iff_not]
    constructor
    · rintro ⟨c,hc,hit⟩ mem
      rw [safe hc _ mem] at hit; contradiction
    · intro missing
      obtain ⟨c,hc,hit,away⟩ := other.omitted _ (ok.vertices.subset hv) missing
      exact ⟨c,List.mem_filter.mpr ⟨hc,decide_eq_true away⟩,hit⟩
  rw [eq] at union
  intro v hv
  apply Classical.byContradiction
  intro missing
  obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil Z ne
  have inS := mark_mem.mpr (other.keep hr)
  have pos : 0 < degree (mark xs) t.edges :=
    degree_pos ok.tree (ok.keep hr) hv (by simp [mark,other.keep hr,missing])
  have bound : ((1 : Nat) : Rat) ≤ (degree (mark xs) t.edges : Rat) :=
    Rat.natCast_le_natCast.mpr pos
  have id := degree_identity ok.tree (intersection tree ok.tree ok.vertices ok.edges other.joined)
  have hit := List.any_eq_true.mpr ⟨r,ok.keep hr,inS⟩
  rw [hit] at id
  simp only [bit,if_true] at id
  have := imbalance_split ok.tree (mark xs)
  grind

end KMST.Closure
