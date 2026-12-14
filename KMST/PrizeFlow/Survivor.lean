import KMST.PrizeFlow.Team

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth

def keep (s : Cash) (E : Set) (xs : List Nat) := xs.filter (fun u => !hit s E u)
def live (i : Input) (s : Cash) (E : Set) (b : Rat) :=
  reaches i s E || decide (0 < pool i s E b)
def survivors (i : Input) (s : Cash) (E : Set) (b : Rat) (xs : List Nat) (v : Nat) :=
  if live i s E b then v :: keep s E xs else keep s E xs

variable {i : Input} {s : Cash} {xs ys : List Nat} {v u : Nat} {E : Set} {b : Rat}

theorem same_perm (a : xs.Nodup) (c : ys.Nodup) (mem : ∀ u, u ∈ xs ↔ u ∈ ys) :
    xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro u;simp only [a.count,c.count,mem]

theorem keep_iff : u ∈ keep s E xs ↔ u ∈ xs ∧ hit s E u = false := by simp [keep]

theorem team_iff (hu : u ∈ i.vertices) : u ∈ team i s ↔ u = i.root ∨ 0 < s.funds u := by
  simp [team,paying,hu]

theorem Team.keep_color (h : Team i s xs) (E : Set) (b : Rat) :
    ((keep s E xs).map (PrizeFlow.merge i s E b).color).Perm (keep s E (team i s)) := by
  have eq : (keep s E xs).map (PrizeFlow.merge i s E b).color = (keep s E xs).map s.color := by
    apply List.map_congr_left;intro u hu
    simp [PrizeFlow.merge,(keep_iff.mp hu).2]
  rw [eq]
  exact h.restrict (fun v => !hit s E v) (by intro u;simp only [h.reg.hit_color])

theorem Regular.team_merge (ok : Regular i s) (valid : E.valid i) (nn : 0 ≤ b) :
    (team i (PrizeFlow.merge i s E b)).Perm
      (survivors i s E b (team i s) (target i s E)) := by
  let w := target i s E
  have nw : hit s E w = true := ok.target_hit _
  have new := ok.merge valid nn
  have nd : (keep s E (team i s)).Nodup := ok.team_nd.sublist List.filter_sublist
  have fresh : w ∉ keep s E (team i s) := by simp [keep_iff,nw]
  have top : w = i.root ↔ reaches i s E = true := by
    constructor
    · intro eq;rw [eq] at nw;exact nw
    · intro yes;exact if_pos yes
  have main (u : Nat) :
      u ∈ team i (PrizeFlow.merge i s E b) ↔
      (u = w ∧ live i s E b = true) ∨ u ∈ keep s E (team i s) := by
    by_cases hu : u ∈ i.vertices
    · rw [team_iff hu,keep_iff,team_iff hu]
      change u = i.root ∨ 0 < (if hit s E u then (if u = w then retained i s E b else 0)
        else s.funds u) ↔ _
      have root : hit s E i.root = reaches i s E := rfl
      simp only [retained,live,Bool.or_eq_true,decide_eq_true_eq]
      grind
    · have no : u ∉ team i (PrizeFlow.merge i s E b) := fun mem => hu (new.team_mem mem).1
      have no' : u ∉ team i s := fun mem => hu (ok.team_mem mem).1
      have diff : u ≠ w := by intro eq;rw [eq] at hu;exact hu (ok.target_mem valid)
      simp [no,no',diff,keep_iff]
  unfold survivors
  split
  · rename_i yes
    apply same_perm new.team_nd (List.nodup_cons.mpr ⟨fresh,nd⟩)
    intro u;rw [main];simp [yes,w]
  · rename_i no
    apply same_perm new.team_nd nd
    intro u;rw [main];simp [no]

theorem Team.merge (h : Team i s xs) (valid : E.valid i) (nn : 0 ≤ b)
    (mem : live i s E b = true → v ∈ i.vertices ∧ hit s E v = true)
    (forced : reaches i s E = true → v = i.root) :
    Team i (PrizeFlow.merge i s E b) (survivors i s E b xs v) := by
  have stay : keep s E xs ⊆ i.vertices := fun _ hu => h.sub (keep_iff.mp hu).1
  refine ⟨h.reg.merge valid nn,?_,?_,?_⟩
  · unfold survivors;split
    · exact List.cons_subset.mpr ⟨(mem (by assumption)).1,stay⟩
    · exact stay
  · by_cases yes : reaches i s E = true
    · have on : live i s E b = true := by simp [live,yes]
      simp [survivors,on,forced yes]
    · have hr : i.root ∈ keep s E xs := keep_iff.mpr ⟨h.root,Bool.eq_false_iff.mpr yes⟩
      unfold survivors;split
      · exact List.mem_cons_of_mem _ hr
      · exact hr
  · apply List.Perm.trans _ (h.reg.team_merge valid nn).symm
    unfold survivors;split
    · rename_i yes
      rw [List.map_cons,show (PrizeFlow.merge i s E b).color v = target i s E from
        if_pos (mem yes).2]
      exact (h.keep_color E b).cons _
    · exact h.keep_color E b

theorem Regular.pool_nn (ok : Regular i s) (E : Set) (nn : 0 ≤ b) :
    0 ≤ pool i s E b := by
  have pos : 0 ≤ value i s (hit s E) := by
    apply total_nonneg;intro v hv;split
    · exact ok.nn _ hv
    · exact Rat.le_refl
  unfold pool;grind

theorem Regular.bonus_live (ok : Regular i s) (E : Set) (pos : 0 < b) :
    live i s E b = true := by
  have h := ok.pool_nn E (Rat.le_refl (a := 0))
  rw [live,Bool.or_eq_true,decide_eq_true_eq]
  apply Or.inr;unfold pool at *;grind

theorem Team.live_of_hit (h : Team i s xs) (mem : u ∈ xs) (yes : hit s E u = true)
    (nn : 0 ≤ b) : live i s E b = true := by
  have hc := (h.active (u := u)).mpr ⟨_,mem,rfl⟩
  have hu := (h.reg.team_mem hc).1
  have touch : hit s E (s.color u) = true := (h.reg.hit_color _ _).trans yes
  rcases (team_iff hu).mp hc with root|pos
  · rw [root] at touch
    exact Bool.or_eq_true_iff.mpr (Or.inl touch)
  have amount : s.funds (s.color u) ≤ value i s (hit s E) := by
    have sub : [s.color u] ⊆ i.vertices := List.cons_subset.mpr ⟨hu,by simp⟩
    have le := subset_total (f := fun v => if hit s E v then s.funds v else 0)
      (by simp) List.nodup_range sub (by
        intro v hv _
        dsimp only
        split
        · exact h.reg.nn _ hv
        · exact Rat.le_refl)
    simpa only [total,touch,↓reduceIte,Rat.add_zero] using le
  rw [live,Bool.or_eq_true,decide_eq_true_eq]
  apply Or.inr;unfold pool;grind

end KMST.PrizeFlow
