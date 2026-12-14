import KMST.History.Root

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The deterministic history update for one additional connection.
The incoming list consists of the live representatives affected at the
current time, including the root precisely in the root case. -/
namespace KMST.History
open Growth Support

structure Operation where
  n : Nat
  root : Nat
  past : List Stage
  live : List Nat
  funds : Nat → Rat
  off : Nat → Rat

namespace Operation

def views (a : Operation) := annotate a.past
def ids (a : Operation) := (List.range a.n).filter (fun v => decide (Involved a.views a.live v))
def reaches (a : Operation) := decide (a.root ∈ a.live)
def D (a : Operation) := decrease (windows a.views)
def pool (a : Operation) (b : Rat) := bonus a.views a.ids a.funds b
def freeze (a : Operation) (b : Rat) := if a.reaches then a.pool b else 0
def leftover (a : Operation) (b : Rat) := if a.reaches then 0 else a.pool b
def oldAccount (a : Operation) := exclude a.root (previous a.views a.off a.funds)
def account (a : Operation) (b : Rat) (v : Nat) :=
  exclude a.root (after a.views a.off (a.leftover b) v)

def children (a : Operation) (b : Rat) :=
  if a.reaches then pureRow a.root else split a.views a.ids a.funds b

structure Legal (a : Operation) : Prop where
  order : a.past.Pairwise Precedes
  valid : ∀ s ∈ a.past, Suitable s
  range : ∀ s ∈ a.past, s.alive ⊆ List.range a.n
  rootLive : ∀ s ∈ a.past, a.root ∈ s.alive
  incoming : ∀ s ∈ a.past, a.live ⊆ s.alive
  known : a.live ⊆ List.range a.n
  nn : ∀ v ∈ a.live, 0 ≤ a.funds v
  supp : ∀ v, v ∉ a.live → a.funds v = 0
  progress : 0 < a.D

variable {a : Operation} {b : Rat} {u v : Nat}

theorem source {x : View} (hx : x ∈ a.views) : x.base ∈ a.past := by
  rw [← base_eq a.past]
  exact List.mem_map.mpr ⟨x,hx,rfl⟩

theorem Legal.cover (ok : Legal a) : covers a.views a.ids a.live := by
  intro u
  rw [ids,List.mem_filter,decide_eq_true_eq]
  refine ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
  rcases h with live|⟨x,hx,inside⟩
  · exact ok.known live
  · exact ok.range _ (source hx) (List.mem_filter.mp inside).1

theorem Legal.geometry (ok : Legal a) : Geometry a.views a.ids a.live a.funds := by
  have sub (x : View) (hx : x ∈ a.views) : x.base.inside ⊆ a.ids :=
    fun _ h => (ok.cover _).mpr (Or.inr ⟨x,hx,h⟩)
  have order : Ordered a.views := by
    apply (List.pairwise_map (f := View.base) (R := Precedes)).mp
    rw [views,base_eq];exact ok.order
  refine ⟨fun _ h => chosen ok.valid h,order,fun _ hx => ok.incoming _ (source hx),
    ok.cover,clean ok.valid sub,List.nodup_range.sublist List.filter_sublist,?_,?_⟩
  · intro v _
    by_cases mem : v ∈ a.live
    · exact ok.nn v mem
    · rw [ok.supp v mem];exact Rat.le_refl
  · exact fun u no => ok.supp u (fun h => no ((ok.cover _).mpr (Or.inl h)))

theorem Legal.active (ok : Legal a) (hv : v ∈ a.ids) : Present a.views v :=
  present ok.geometry.order ok.geometry.persist ((ok.cover v).mp hv)

theorem Legal.root_mem (ok : Legal a) (reach : a.reaches = true) : a.root ∈ a.ids :=
  (ok.cover _).mpr (Or.inl (of_decide_eq_true reach))

theorem Legal.law (ok : Legal a) (lo : 0 < b) (hi : b ≤ 1) :
    Law (a.children b) ∧ (a.children b).length ≤ a.n ∧
      ∀ d ∈ a.children b, d.item ∈ a.ids := by
  have len : a.ids.length ≤ a.n :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  rw [children];split
  · rename_i reach
    have mem := ok.root_mem reach
    refine ⟨pure_law _,Nat.le_trans (List.length_pos_of_mem mem) len,?_⟩
    exact List.forall_mem_cons.mpr ⟨mem,by simp⟩
  · obtain ⟨law,perm,_⟩ := nonroot ok.geometry a.off ok.progress lo hi
    have eq := perm.length_eq
    rw [List.length_map] at eq
    exact ⟨law,Nat.le_trans (Nat.le_of_eq eq) len,
      fun d h => perm.mem_iff.mp (List.mem_map.mpr ⟨_,h,rfl⟩)⟩

theorem Legal.loss (ok : Legal a) (lo : 0 < b) (hi : b ≤ 1)
    {us : List Nat} (nd : us.Nodup) :
    total a.oldAccount us - avg (a.children b) (onSet (a.account b) us) ≤
      (1-b)*a.D + a.freeze b := by
  obtain ⟨law,perm,loss⟩ := nonroot ok.geometry a.off ok.progress lo hi
  unfold children freeze account leftover
  cases reach : a.reaches with
  | true =>
    simp only [↓reduceIte,pure_avg]
    exact History.root ok.geometry (fun _ h => ok.rootLive _ (source h)) (ok.root_mem reach)
      nd a.off b
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,Rat.add_zero]
    have eq : (fun v => total (exclude a.root (after a.views a.off (a.pool b) v)) us) =
        onSet (after a.views a.off (a.pool b)) (us.filter (fun u => u != a.root)) := by
      funext v;exact exclude_sum _ _ _
    rw [oldAccount,exclude_sum]
    unfold onSet
    rw [eq]
    exact loss _ (nd.sublist List.filter_sublist)

theorem Legal.unchanged (ok : Legal a) (hv : v ∈ a.ids) (no : u ∉ a.ids) :
    a.oldAccount u = a.account b v u := by
  have different : v ≠ u := by intro e;rw [e] at hv;contradiction
  have geo := ok.geometry
  simp only [oldAccount,account,exclude,previous,after,original_eq,revised_eq geo.picked,
    old_zero geo.cover no,geo.support _ no,relevant_zero geo.picked geo.cover hv no,if_neg different]

theorem Legal.miss (ok : Legal a) (lo : 0 < b) (hi : b ≤ 1)
    {us : List Nat} (miss : ∀ u ∈ us, u ∉ a.ids) :
    avg (a.children b) (onSet (a.account b) us) = total a.oldAccount us := by
  obtain ⟨law,_,mem⟩ := ok.law lo hi
  refine Eq.trans ?_ (avg_fixed law (total a.oldAccount us))
  apply avg_congr
  intro v hv
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hv
  exact total_congr (fun u hu => (ok.unchanged (mem d hd) (miss u hu)).symm)

theorem Legal.history (ok : Legal a) (hv : v ∈ a.ids) :
    a.views.Pairwise (fun x y => y.fresh v ⊆ x.fresh v) ∧
      (∀ x ∈ a.views, (x.fresh v).Nodup ∧ v ∈ x.fresh v ∧ x.base.hit (x.owner v) = true) ∧
      (∀ u, original a.views u ≠ revised a.views v u → Present a.views u) := by
  have presentV := ok.active hv
  have g := ok.geometry
  refine ⟨intervals ok.valid ok.order presentV,?_,?_⟩
  · intro x hx
    have h := g.picked _ hx
    exact ⟨fresh_nodup h (ok.valid _ (source hx)).2.1 _,always_selected presentV hx,owner_hit h _⟩
  · intro u ne
    apply ok.active
    apply Classical.byContradiction
    intro no
    exact ne (by rw [original_eq,revised_eq g.picked,old_zero g.cover no,
      relevant_zero g.picked g.cover hv no])

theorem Legal.charged (ok : Legal a) (lo : 0 < b) (hi : b ≤ 1)
    {us : List Nat} (nd : us.Nodup) (touch : Bool)
    (miss : touch = false → ∀ u ∈ us, u ∉ a.ids) :
    total a.oldAccount us - avg (a.children b) (onSet (a.account b) us) ≤
      (1-b)*(if touch then a.D else 0) + a.freeze b := by
  cases touch with
  | true => exact ok.loss lo hi nd
  | false =>
    have nn := total_nonneg ok.geometry.nn
    have pos := Rat.mul_pos lo ok.progress
    rw [ok.miss lo hi (miss rfl),freeze,pool,bonus]
    change 0 < b * decrease (windows a.views) at pos
    split <;> grind

theorem Legal.no_change (ok : Legal a) (lo : 0 < b) (hi : b ≤ 1)
    {d : Weight Nat} (hd : d ∈ a.children b) (no : u ∉ a.ids) :
    original a.views u = revised a.views d.item u := by
  have hv := (ok.law lo hi).2.2 _ hd
  have geo := ok.geometry
  rw [original_eq,revised_eq geo.picked,old_zero geo.cover no,relevant_zero geo.picked geo.cover hv no]

end Operation
end KMST.History
