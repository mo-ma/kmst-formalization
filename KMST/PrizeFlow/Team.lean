import KMST.PrizeFlow.Process

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

/-! A representative list has exactly one member in each active
component, with the root representing itself. Projection onto component
indices makes this property independent of the history row. -/
namespace KMST.PrizeFlow
open Growth

def Coarser (s t : Cash) := ∀ u v, s.color u = s.color v → t.color u = t.color v

structure Team (i : Input) (s : Cash) (xs : List Nat) : Prop where
  reg : Regular i s
  sub : xs ⊆ i.vertices
  root : i.root ∈ xs
  perm : (xs.map s.color).Perm (team i s)

variable {i : Input} {s t : Cash} {xs : List Nat} {v u : Nat} {E : Set}

theorem Coarser.refl (s : Cash) : Coarser s s := fun _ _ h => h
theorem Coarser.trans {r : Cash} (h : Coarser s t) (g : Coarser t r) :
    Coarser s r := fun u v eq => g u v (h u v eq)

theorem Regular.to_merge (ok : Regular i s) (E : Set) (b : Rat) :
    Coarser s (PrizeFlow.merge i s E b) :=
  fun u v h => (ok.merged _ _ _ u v).mpr (Or.inl h)

theorem Coarser.hit (h : Coarser s t) (yes : PrizeFlow.hit s E v = true) :
    PrizeFlow.hit t E v = true := by
  obtain ⟨w,hw,eq⟩ := touches_iff.mp yes
  exact touches_iff.mpr ⟨_,hw,h _ _ eq⟩

theorem Coarser.merge (h : Coarser s t) (a : Regular i s) (b : Regular i t) (E : Set)
    (c d : Rat) : Coarser (PrizeFlow.merge i s E c) (PrizeFlow.merge i t E d) := by
  intro u v eq
  rw [a.merged] at eq
  rw [b.merged]
  exact eq.imp (h u v) (fun p => ⟨h.hit p.1,h.hit p.2⟩)

theorem Regular.team_self (ok : Regular i s) : Team i s (team i s) := by
  refine ⟨ok,fun _ h => (ok.team_mem h).1,List.mem_cons_self,?_⟩
  have eq : (team i s).map s.color = team i s := by
    calc
      _ = (team i s).map id := List.map_congr_left (fun _ h => (ok.team_mem h).2)
      _ = team i s := List.map_id _
  rw [eq]

theorem Team.nd_color (h : Team i s xs) : (xs.map s.color).Nodup :=
  h.perm.nodup_iff.mpr h.reg.team_nd

theorem Team.distinct (h : Team i s xs) : xs.Nodup := by
  have pw := List.pairwise_map.mp h.nd_color
  exact pw.imp (fun ne eq => ne (congrArg _ eq))

theorem Team.unique (h : Team i s xs) (hu : u ∈ xs) (hv : v ∈ xs)
    (eq : s.color u = s.color v) : u = v := by
  have nd := h.nd_color
  clear h
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp hu with rfl|hu' <;> rcases List.mem_cons.mp hv with rfl|hv'
    · rfl
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,hv',eq.symm⟩))
    · exact False.elim (nd.1 (List.mem_map.mpr ⟨_,hu',eq⟩))
    · exact ih hu' hv' nd.2

theorem Team.active (h : Team i s xs) :
    s.color u ∈ team i s ↔ ∃ v ∈ xs, s.color v = s.color u := by
  rw [← h.perm.mem_iff,List.mem_map]

theorem Team.restrict (h : Team i s xs) (P : Nat → Bool) (stable : ∀ u, P (s.color u) = P u) :
    ((xs.filter P).map s.color).Perm ((team i s).filter P) := by
  have eq : (P ∘ s.color) = P := funext stable
  have perm := h.perm.filter P
  rw [List.filter_map,eq] at perm
  exact perm

theorem Team.incoming (h : Team i s xs) (E : Set) :
    ((xs.filter (hit s E)).map s.color).Perm ((team i s).filter (hit s E)) :=
  h.restrict _ (h.reg.hit_color _)

theorem Team.funds (h : Team i s xs) (E : Set) :
    total (fun v => s.funds (s.color v)) (xs.filter (hit s E)) = value i s (hit s E) := by
  rw [← total_map s.funds s.color,total_perm _ (h.incoming E),filter_total,team,total]
  have root : (if hit s E i.root then s.funds i.root else 0) = 0 := by simp [h.reg.empty]
  rw [root,Rat.zero_add,paying,filter_total]
  apply total_congr
  intro v hv
  have := h.reg.nn v hv
  simp only [decide_eq_true_eq]
  grind

end KMST.PrizeFlow
