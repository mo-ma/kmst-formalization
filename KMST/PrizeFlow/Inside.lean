import KMST.PrizeFlow.Balance
import KMST.Closure.Measure

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth

def region (i : Input) (S : Nat → Bool) := i.vertices.filter S

def wholly (i : Input) (us : List Nat) : Growth.Test := fun c =>
  nonroot i c && decide (c.owner ∈ us) &&
    i.vertices.all (fun v => !c.side v || decide (v ∈ us))

def Covered (i : Input) (p : Population) (c : Site) :=
  let us := region i c.side
  net i p us ≤ integrate i p.bands (wholly i us)

variable {i : Input} {p : Population} {a : Budget} {s : Cash} {us : List Nat}
  {c : Site} {E : Set} {x : Band} {v : Nat} {shadow : Cash}

theorem wholly_iff : wholly i us c = true ↔ nonroot i c = true ∧ c.owner ∈ us ∧
    ∀ u ∈ i.vertices, c.side u = true → u ∈ us := by
  simp [wholly,List.all_eq_true,and_assoc]
  grind

theorem Closed.whole (cl : Closed s us) (i : Input) (v : Nat) :
    wholly i us (cell s v) = meets i us (cell s v) := by
  rw [Bool.eq_iff_iff,wholly_iff,meets,Bool.and_eq_true]
  change (_ ∧ v ∈ us ∧ _) ↔ _ ∧ touches s us v = true
  rw [cl.test]
  exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,fun _ _ hv => cl _ _ (eq_of_beq hv) h.2⟩⟩

theorem Chain.whole (ch : Chain i a.cash shadow p.bands) (cl : Closed a.cash us) :
    integrate i p.bands (wholly i us) = integrate i p.bands (meets i us) := by
  apply total_congr
  intro x hx
  simp only [rate,group,total_map,(cl.pull (ch.past _ hx)).whole]

theorem Regular.side_off (reg : Regular i s) (off : hit s E v = false) :
    (cell (PrizeFlow.merge i s E 0) v).side = (cell s v).side := by
  funext u
  rw [Bool.eq_iff_iff]
  simp only [cell,beq_iff_eq,reg.merged,off,Bool.false_eq_true,and_false,or_false]

theorem rate_wholly (reg : Regular i s) (valid : E.valid i)
    (has : 0 < ((team i s).filter (hit s E)).length)
    (away : ∀ u ∈ E.nodes, u ∉ us) :
    rate (group i s) (wholly i us) ≤ rate (group i (merge i s E 0)) (wholly i us) := by
  let f := fun u => bit (wholly i us (cell s u))
  let g := fun u => bit (wholly i us (cell (merge i s E 0) u))
  have le : total f (team i s) = total g (keep s E (team i s)) := by
    rw [keep,filter_total]
    apply total_congr
    intro v _
    cases hv : hit s E v with
    | false =>
      have eq := reg.side_off hv
      simp only [f,g,wholly,nonroot,eq,Bool.not_false,if_true]
      rfl
    | true =>
      have no : ¬ wholly i us (cell s v) = true := by
        intro yes
        obtain ⟨u,hu,eq⟩ := touches_iff.mp hv
        exact away _ hu ((wholly_iff.mp yes).2.2 u (valid hu) (beq_iff_eq.mpr eq))
      simp [f,bit,no]
  rw [rate,group,total_map,rate,group,total_map]
  change total f _ ≤ total g _
  rw [le,total_perm _ (reg.team_merge valid Rat.le_refl),survivors,if_pos (reg.active_join has),total]
  have nn : 0 ≤ g (target i s E) := by unfold g bit;split <;> grind
  grind

theorem Balance.new_cover (h : Balance i a p) (ok : Budget.Sound i (prize i) explicit.beta a)
    (ch : Chain i a.cash shadow p.bands) (hc : c ∈ idle i a.cash) : Covered i p c := by
  have safe := idle_safe ok.regular hc
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
  let us := region i (cell a.cash v).side
  have cl : Closed a.cash us := by
    intro u w eq hw
    obtain ⟨mem,yes⟩ := List.mem_filter.mp hw
    exact List.mem_filter.mpr ⟨h.bounds _ _ eq mem,beq_iff_eq.mpr (eq.trans (eq_of_beq yes))⟩
  have out : i.root ∉ us := by simp [us,region,safe]
  have no : a.cash.color v ∉ team i a.cash := of_decide_eq_true (List.mem_filter.mp hv).2
  have zero : available i a.cash us = 0 := by
    apply total_zero
    intro u hu
    split
    · rename_i yes
      have eq : a.cash.color u = a.cash.color v :=
        eq_of_beq (List.mem_filter.mp ((cl.test _).mp yes)).2
      have nn := ok.regular.nn _ hu
      by_cases pos : 0 < a.cash.funds u
      · have active := (team_iff hu).mpr (Or.inr pos)
        exact False.elim (no (by rw [← eq,(ok.regular.team_mem active).2];exact active))
      · grind
    · rfl
  have eq := h.exact ok cl (List.nodup_range.sublist List.filter_sublist) List.filter_sublist.subset
  change net i p us ≤ integrate i p.bands (wholly i us)
  rw [eq,if_neg out,zero,ch.whole cl,Rat.add_zero,Rat.add_zero]
  exact Rat.le_refl

end KMST.PrizeFlow
