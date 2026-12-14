import KMST.Bridge.Frame

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Inactive components cost at most one unit of degree deficit for
each of the two distinguished vertices that is currently inactive. -/
namespace KMST.Bridge
open Growth Closure

def score (t : Tree) (r v : Nat) (S : Mask) :=
  imbalanceAt t S + bit (S r) + bit (S v)

variable {i j : Input} {D : List Site} {s : State} {t : Tree} {r v : Nat}

theorem bit_union {A B : Mask} (dis : Apart A B) (w : Nat) :
    bit (A w || B w) = bit (A w) + bit (B w) := by
  cases a : A w <;> cases b : B w
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact False.elim (dis w a b)

theorem score_union {A B : Mask} (dis : Apart A B) :
    score t r v (fun x => A x || B x) = score t r v A + score t r v B := by
  unfold score
  rw [imbalance_union dis,bit_union dis,bit_union dis];grind

theorem bit_ge (b : Bool) : 0 ≤ bit b := by cases b <;> decide

theorem Frame.score_part (fr : Frame i D t r v) {c : Site} (hc : c ∈ D) :
    0 ≤ score t r v c.side := by
  have id := degree_identity fr.tree (fr.fam.2 _ hc)
  have br := bit_ge (c.side r)
  have bv := bit_ge (c.side v)
  unfold score
  cases eq : t.vertices.any c.side with
  | false =>
    rw [eq] at id
    have ge := Rat.natCast_nonneg (a := degree c.side t.edges)
    have z : bit false = 0 := rfl
    grind
  | true =>
    obtain ⟨x,hx,hit⟩ := List.any_eq_true.mp eq
    have root := List.mem_range.mpr i.validRoot
    have away : c.side i.root = false :=
      Bool.eq_false_iff.mpr (fun bad => (fr.paid _ hc _ root bad).1 List.mem_cons_self)
    have pos : 0 < degree c.side t.edges := degree_pos fr.tree hx (fr.fixed List.mem_cons_self)
      (by rw [hit,away];decide)
    rw [eq,show bit true = 1 from rfl] at id
    by_cases one : degree c.side t.edges = 1
    · rw [one] at id
      rcases fr.leaf _ hc one with h|h <;> rw [h,show bit true = 1 from rfl] <;> grind
    · have ge := Rat.natCast_le_natCast.mpr (show 2 ≤ degree c.side t.edges by omega)
      grind

theorem Layer.idle_bound (l : Layer i j D s) (fr : Frame i D t r v) :
    0 ≤ score t r v (idle j s) := by
  classical
  let ds := D.filter (fun c => decide (Sub c.side (idle j s)))
  have sub : ds ⊆ D := List.filter_sublist.subset
  have good : 0 ≤ score t r v (cup ds) := by
    apply union_nonneg _ _ (fun h => score_union h) (fr.fam.1.sublist sub)
      (fun _ hd => fr.score_part (sub hd))
    have empty : cup [] = (fun _ => false) := rfl
    simp only [empty,score,imbalanceAt,List.countP_false,show bit false = 0 from rfl];grind
  have agree (x : Nat) (hx : x ∈ t.vertices) : cup ds x = idle j s x := by
    rw [Bool.eq_iff_iff,cup_iff]
    constructor
    · rintro ⟨c,hc,hit⟩
      have inside : Sub c.side (idle j s) := of_decide_eq_true (List.mem_filter.mp hc).2
      exact inside x hit
    · intro hit
      obtain ⟨c,hc,yes,inside⟩ := l.cover x (List.mem_range.mpr (fr.tree.valid _ hx)) hit
      exact ⟨_,List.mem_filter.mpr ⟨hc,decide_eq_true inside⟩,yes⟩
  unfold score at *
  rw [imbalance_congr fr.tree agree,agree _ fr.first,agree _ fr.last] at good
  exact good

theorem Layer.sum (l : Layer i j D s) (fr : Frame i D t r v) :
    imbalanceAt t (idle j s) + total (fun a => imbalanceAt t (part s a)) (activeIds j s) = -2 := by
  let ids := activeIds j s
  have fresh : j.G.n ∉ ids := fun h => Nat.lt_irrefl _ (List.mem_range.mp (ids_valid l.inv h))
  let lab := fun w => if s.color w ∈ ids then s.color w else j.G.n
  have nd := List.nodup_cons.mpr ⟨fresh,ids_distinct j s⟩
  have all : ∀ w ∈ t.vertices, lab w ∈ j.G.n :: ids := by
    intro w _
    unfold lab;split <;> simp_all only [List.mem_cons,true_or,or_true]
  have sum := tree_sum fr.tree nd lab all
  have first : (fun w => lab w == j.G.n) = idle j s := by
    funext w
    change ((if s.color w ∈ ids then s.color w else j.G.n) == j.G.n) = decide (s.color w ∉ ids)
    by_cases ha : s.color w ∈ ids
    · have ne : s.color w ≠ j.G.n := fun eq => fresh (eq ▸ ha)
      simp [ha,ne]
    · simp [ha]
  have rest : total (fun a => imbalanceAt t (fun w => lab w == a)) ids =
      total (fun a => imbalanceAt t (part s a)) ids := by
    apply total_congr
    intro a ha
    have eq : (fun w => lab w == a) = part s a := by
      funext w
      have ne : j.G.n ≠ a := fun e => fresh (e ▸ ha)
      by_cases hc : s.color w ∈ ids
      · simp [part,lab,hc]
      · have diff : s.color w ≠ a := fun e => hc (e ▸ ha)
        rw [Bool.eq_iff_iff];simp [lab,part,ne,hc,diff]
    rw [eq]
  rw [total,first,rest] at sum
  exact sum

end KMST.Bridge
