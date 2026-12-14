import KMST.History.Account

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.History
open Growth Support

variable {as : List View} {vs us live : List Nat} {off bal : Nat → Rat} {r : Nat}

def lost (as : List View) (bal : Nat → Rat) (r u : Nat) :=
  old (windows as) u + bal u - relevant as r u

theorem root_nonneg (geo : Geometry as vs live bal)
    (root : ∀ a ∈ as, r ∈ a.base.alive) {u : Nat} (hu : u ∈ vs) :
    0 ≤ lost as bal r u := by
  have cmp : relevant as r u ≤ old (windows as) u := by
    rw [relevant,old,windows,total_map]
    have nn : 0 ≤ total (fun a : View =>
        (if u ∈ a.window.reps then a.window.width else 0) -
        (if u = a.owner r then a.base.width else 0)) as := by
      apply total_nonneg
      intro a ha
      have mem : a.owner r ∈ a.window.reps := by
        unfold View.owner;split
        · exact List.mem_filter.mpr ⟨root _ ha,by assumption⟩
        · exact geo.picked a ha
      have h : 0 ≤ a.window.width := (geo.clean _ (List.mem_map.mpr ⟨_,ha,rfl⟩)).1
      have eq : a.window.width = a.base.width := rfl
      grind
    rw [total_sub] at nn
    grind
  have := geo.nn u hu
  unfold lost;grind

theorem assigned_time (geo : Geometry as vs live bal) (mem : r ∈ vs) :
    total (relevant as r) vs = elapsed (windows as) := by
  unfold relevant
  rw [exchange,elapsed,windows,total_map]
  apply total_congr
  intro a ha
  have own : a.owner r ∈ vs := by
    unfold View.owner;split
    · exact mem
    · exact (geo.cover _).mpr (Or.inr ⟨_,ha,geo.picked _ ha⟩)
  rw [once vs geo.distinct,if_pos own];rfl

theorem root_loss (geo : Geometry as vs live bal)
    (root : ∀ a ∈ as, r ∈ a.base.alive) (mem : r ∈ vs)
    (nd : us.Nodup) (off : Nat → Rat) (beta : Rat) :
    total (previous as off bal) us - total (after as off 0 r) us ≤
      (1-beta)*decrease (windows as) + bonus as vs bal beta := by
  have eq : total (previous as off bal) us - total (after as off 0 r) us = total (lost as bal r) us := by
    rw [← total_sub]
    apply total_congr
    intro u _
    simp only [previous,after,original_eq,revised_eq geo.picked,lost]
    grind
  have zero (u : Nat) (no : u ∉ vs) : lost as bal r u = 0 := by
    rw [lost,old_zero geo.cover no,geo.support u no,relevant_zero geo.picked geo.cover mem no];grind
  have le : total (lost as bal r) us ≤ total (lost as bal r) vs := by
    rw [restrict_sum geo.distinct nd zero]
    have nn : 0 ≤ total (fun u => lost as bal r u -
        (if inside us u then lost as bal r u else 0)) vs := by
      apply total_nonneg
      intro u hu
      have := root_nonneg geo root hu
      split <;> grind
    rw [total_sub] at nn
    grind
  rw [eq]
  apply Rat.le_trans le
  unfold lost
  rw [total_sub,total_add,total_old geo.clean geo.distinct,assigned_time geo mem,bonus]
  grind

def exclude (r : Nat) (acct : Nat → Rat) (u : Nat) := if u = r then 0 else acct u

theorem exclude_sum (r : Nat) (us : List Nat) (acct : Nat → Rat) :
    total (exclude r acct) us = total acct (us.filter (fun u => u != r)) := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    rw [total,ih,List.filter_cons]
    by_cases eq : u = r
    · simp [exclude,eq,Rat.zero_add]
    · simp [exclude,eq,total]

theorem root (geo : Geometry as vs live bal) (always : ∀ a ∈ as, r ∈ a.base.alive)
    (mem : r ∈ vs) (nd : us.Nodup) (off : Nat → Rat) (beta : Rat) :
    total (exclude r (previous as off bal)) us - total (exclude r (after as off 0 r)) us ≤
      (1-beta)*decrease (windows as) + bonus as vs bal beta := by
  rw [exclude_sum,exclude_sum]
  exact root_loss geo always mem (nd.sublist List.filter_sublist) off beta

end KMST.History
