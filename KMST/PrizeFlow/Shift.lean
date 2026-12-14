import KMST.PrizeFlow.Charges

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

/-! At a retrospective merge, count lost active labels separately
on each union of current components. The root is active on both sides. -/
namespace KMST.PrizeFlow
open Growth

def onList (us : List Nat) (v : Nat) : Rat := if v ∈ us then 1 else 0

variable {i : Input} {s t : Cash} {us : List Nat} {E : Set} {x : Band}
  {a : Budget} {p : Population} {shadow : Cash} {b : Rat}

theorem Closed.pull (closed : Closed t us) (sub : Coarser s t) : Closed s us :=
  fun u v eq => closed _ _ (sub u v eq)

theorem Closed.seed (closed : Closed (merge i s E b) us) (reg : Regular i s)
    {u : Nat} (yes : hit s E u = true) : u ∈ us ↔ E.seed ∈ us := by
  have same := (reg.merged i E b u E.seed).mpr (.inr ⟨yes,endpoint _ List.mem_cons_self⟩)
  exact ⟨closed _ _ same.symm,closed _ _ same⟩

theorem Closed.overlap (closed : Closed (merge i s E b) us) (reg : Regular i s) :
    PrizeFlow.overlap s E us = true ↔ E.seed ∈ us := by
  rw [← closed.unanimous reg (endpoint _ List.mem_cons_self),(closed.previous reg).test]

theorem Regular.census (reg : Regular i s) (closed : Closed s us) :
    rate (group i s) (meets i us) + onList us i.root = total (onList us) (team i s) := by
  have paid : ∀ u ∈ paying i s, bit (meets i us (cell s u)) = onList us u := by
    intro u hu
    have eq := (reg.team_mem (List.mem_cons_of_mem i.root hu)).2
    have ne : i.root ≠ u := fun e => (List.nodup_cons.mp reg.team_nd).1 (e ▸ hu)
    have away : nonroot i (cell s u) = true := by simp [nonroot,cell,reg.rooted,eq,ne]
    have yes : meets i us (cell s u) = true ↔ u ∈ us := by
      simp only [meets,away,Bool.true_and]
      exact closed.test u
    simp only [bit,yes,onList]
  have root : meets i us (cell s i.root) = false := by simp [meets,nonroot,cell]
  rw [rate,group,total_map,team,total,total]
  simp only [root,Bool.false_eq_true,if_false,Rat.zero_add]
  rw [Rat.add_comm];exact congrArg (onList us i.root + ·) (total_congr paid)

theorem Regular.active_join (reg : Regular i s)
    (has : 0 < ((team i s).filter (hit s E)).length) : live i s E 0 = true := by
  obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos has)
  obtain ⟨mem,yes⟩ := List.mem_filter.mp hu
  exact reg.team_self.live_of_hit mem yes Rat.le_refl

theorem fixed_sum {α : Type} (xs : List α) (v : Rat) :
    total (fun _ => v) xs = (xs.length : Rat) * v := by
  induction xs with
  | nil => simp [total,Rat.zero_mul]
  | cons x xs ih => simp only [total,ih,List.length_cons,Rat.natCast_add];grind

theorem shift (reg : Regular i x.part) (valid : E.valid i) (has : 0 < x.count i E)
    (closed : Closed (merge i x.part E 0) us) :
    x.width * rate (group i x.part) (meets i us) =
      (x.join i E).width * rate (group i (x.join i E).part) (meets i us) +
        (if E.seed ∈ us then x.drop i E else 0) := by
  let s := x.part
  let f := onList us
  let selected := (team i s).filter (hit s E)
  have first := reg.census (closed.previous reg)
  have second := (reg.merge valid (Rat.le_refl (a := 0))).census closed
  rw [total_perm _ (reg.team_merge valid Rat.le_refl),survivors,
    if_pos (reg.active_join has),total] at second
  have eq : total f (team i s) = total f selected + total f (keep s E (team i s)) :=
    (total_perm f (List.filter_append_perm (hit s E) _)).symm.trans (total_append _ _ _)
  have subset : total f selected = (x.count i E : Rat) * f E.seed := by
    refine (total_congr (g := fun _ => f E.seed) ?_).trans (fixed_sum _ _)
    intro u hu
    simp only [f,onList,closed.seed reg (List.mem_filter.mp hu).2]
  have head : f (target i s E) = f E.seed := by
    simp only [s,f,onList,closed.seed reg (reg.target_hit E (j := i))]
  rw [subset] at eq
  unfold f s at head eq
  simp only [Band.join,Band.drop]
  rw [head] at second
  by_cases mem : E.seed ∈ us <;> simp only [onList,mem,↓reduceIte] at * <;> grind

theorem Chain.decrease (ch : Chain i a.cash shadow p.bands)
    (reg : Regular i a.cash) (valid : E.valid i) (has : Joined i p.bands E)
    (closed : Closed (merge i a.cash E b) us) :
    integrate i p.bands (meets i us) =
      integrate i (p.bands.map (Band.join i E)) (meets i us) +
        (if E.seed ∈ us then D i p.bands E else 0) := by
  have each (x : Band) (hx : x ∈ p.bands) :=
    shift (ch.regular _ hx) valid (has _ hx)
      (closed.pull ((ch.past _ hx).merge (ch.regular _ hx) reg E 0 b))
  unfold integrate D
  rw [total_map,total_congr each,total_add]
  by_cases yes : E.seed ∈ us
  · simp [yes]
  · simp only [yes,if_false]
    rw [total_zero (f := fun _ : Band => (0:Rat)) (fun _ _ => rfl)]

end KMST.PrizeFlow
