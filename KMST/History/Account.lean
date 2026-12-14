import KMST.History.Time

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.History
open Growth Reassignment Support

def bonus (as : List View) (vs : List Nat) (bal : Nat → Rat) (beta : Rat) :=
  total bal vs + beta * decrease (windows as)

def previous (as : List View) (off bal : Nat → Rat) (u : Nat) :=
  original as u + bal u + off u

def after (as : List View) (off : Nat → Rat) (credit : Rat) (v u : Nat) :=
  revised as v u + (if v = u then credit else 0) + off u

def base (as : List View) (off : Nat → Rat) (u : Nat) := stable as u + off u

def covers (as : List View) (vs live : List Nat) :=
  ∀ u, u ∈ vs ↔ Involved as live u

def inside (us : List Nat) (v : Nat) := decide (v ∈ us)

variable {as : List View} {vs us live : List Nat} {off bal : Nat → Rat} {beta : Rat}
  {v u : Nat}

theorem exchange {α β : Type} (xs : List α) (ys : List β) (f : α → β → Rat) :
    total (fun x => total (f x) ys) xs =
      total (fun y => total (fun x => f x y) xs) ys := by
  induction xs with
  | nil => exact (total_zero (xs := ys) (f := fun _ => (0:Rat)) (fun _ _ => rfl)).symm
  | cons x xs ih => simp only [total,total_add,ih]

theorem restrict_sum (nd : vs.Nodup) (distinct : us.Nodup) {f : Nat → Rat}
    (zero : ∀ u, u ∉ vs → f u = 0) :
    total f us = total (fun v => if inside us v then f v else 0) vs := by
  let c := fun u v => if v = u then f u else 0
  calc
    _ = total (fun u => total (c u) vs) us := by
      apply total_congr
      intro u _
      simp only [c,once vs nd]
      split
      · rfl
      · exact zero _ (by assumption)
    _ = _ := by
      rw [exchange]
      apply total_congr
      intro v _
      have eq : (fun u => c u v) = fun u => if u = v then f v else 0 := by
        funext u
        unfold c;split <;> grind
      rw [eq,once us distinct]
      simp [inside]

theorem old_zero (cover : covers as vs live) (no : u ∉ vs) : old (windows as) u = 0 := by
  apply total_zero
  intro w hw
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
  exact if_neg (fun mem => no ((cover _).mpr (Or.inr ⟨a,ha,mem⟩)))

theorem relevant_zero (ok : Picks as) (cover : covers as vs live)
    (hv : v ∈ vs) (no : u ∉ vs) : relevant as v u = 0 := by
  apply total_zero
  intro a ha
  have mem : a.owner v ∈ vs := by
    unfold View.owner;split
    · exact hv
    · exact (cover _).mpr (Or.inr ⟨_,ha,ok _ ha⟩)
  exact if_neg (by intro eq;rw [eq] at no;contradiction)

theorem old_sum (cover : covers as vs live) (nd : vs.Nodup) (distinct : us.Nodup)
    (supp : ∀ u, u ∉ vs → bal u = 0) (off : Nat → Rat) (beta : Rat) :
    total (previous as off bal) us = total (base as off) us +
      restricted (inside us) Row.cap (candidates (windows as) vs bal beta) := by
  have eq : previous as off bal = fun u => base as off u + (old (windows as) u + bal u) := by
    funext u;rw [previous,original_eq,base];grind
  rw [eq,total_add,restricted,candidates,total_map,total_perm _ (sort_spec _ _).1]
  exact congrArg (_ + ·) (restrict_sum nd distinct
    (f := fun u => old (windows as) u + bal u)
    (fun u no => by dsimp only;rw [old_zero cover no,supp _ no,Rat.add_zero]))

theorem new_sum (ok : Picks as) (order : Ordered as) (persist : ∀ a ∈ as, live ⊆ a.base.alive)
    (cover : covers as vs live) (nd : vs.Nodup) (distinct : us.Nodup)
    (hv : v ∈ vs) (off bal : Nat → Rat) (beta : Rat) :
    total (after as off (bonus as vs bal beta) v) us = total (base as off) us +
      used (inside us) (candidates (windows as) vs bal beta)
        (actual (windows as) (horizon (windows as) vs bal beta)) v := by
  let c := fun u => relevant as v u + if v = u then bonus as vs bal beta else 0
  have eq : after as off (bonus as vs bal beta) v = fun u => base as off u + c u := by
    funext u;rw [after,revised_eq ok,base];unfold c;grind
  have zero (u : Nat) (no : u ∉ vs) : c u = 0 := by
    unfold c
    rw [relevant_zero ok cover hv no,if_neg (by intro e;subst u;contradiction),Rat.zero_add]
  rw [eq,total_add,restrict_sum nd distinct zero,used,restricted,candidates,total_map,
    total_perm _ (sort_spec _ _).1]
  apply congrArg (_ + ·)
  apply total_congr
  intro u _
  change (if inside us u then c u else 0) =
    (if inside us u then actual (windows as) (horizon (windows as) vs bal beta) v u else 0)
  unfold c
  rw [relevant_eq ok order persist ((cover _).mp hv)]
  simp only [actual,horizon,bonus]
  grind

theorem avg_fixed {α : Type} {ds : List (Weight α)} (law : Law ds) (c : Rat) :
    avg ds (fun _ => c) = c := by
  calc
    _ = total (fun d => c*d.mass) ds := total_congr (fun _ _ => Rat.mul_comm _ _)
    _ = c := by rw [total_mul,law.2,Rat.mul_one]

structure Geometry (as : List View) (vs live : List Nat) (bal : Nat → Rat) : Prop where
  picked : Picks as
  order : Ordered as
  persist : ∀ a ∈ as, live ⊆ a.base.alive
  cover : covers as vs live
  clean : Clean (windows as) vs
  distinct : vs.Nodup
  nn : ∀ v ∈ vs, 0 ≤ bal v
  support : ∀ u, u ∉ vs → bal u = 0

def split (as : List View) (vs : List Nat) (bal : Nat → Rat) (beta : Rat) :=
  choices (candidates (windows as) vs bal beta)

theorem nonroot (geo : Geometry as vs live bal) (off : Nat → Rat)
    (pos : 0 < decrease (windows as)) (lo : 0 < beta) (hi : beta ≤ 1) :
    let ds := split as vs bal beta
    let pooled := bonus as vs bal beta
    Law ds ∧ (ds.map Weight.item).Perm vs ∧
    ∀ us : List Nat, us.Nodup →
      total (previous as off bal) us - avg ds (onSet (after as off pooled) us) ≤
        (1-beta)*decrease (windows as) := by
  intro ds pooled
  obtain ⟨law,perm,bound⟩ := candidates_spec geo.clean geo.distinct geo.nn pos lo hi
  refine ⟨law,perm,?_⟩
  intro us nd
  let xs := candidates (windows as) vs bal beta
  let costs := used (inside us) xs (actual (windows as) (horizon (windows as) vs bal beta))
  have eq : avg ds (onSet (after as off pooled) us) =
      avg ds (fun v => total (base as off) us + costs v) := by
    apply avg_congr
    intro v hv
    exact new_sum geo.picked geo.order geo.persist geo.cover geo.distinct nd
      (perm.mem_iff.mp hv) _ _ _
  rw [eq,avg_add,avg_fixed (ds := ds) law,old_sum geo.cover geo.distinct nd geo.support off beta]
  have le : restricted (inside us) Row.cap xs - avg ds costs ≤ (1-beta)*decrease (windows as) :=
    bound (inside us)
  unfold xs at le
  grind

end KMST.History
