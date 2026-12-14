import KMST.History.Select

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Decompose a representative's time into the unaffected part and
the part charged to this operation. The latter is exactly the old
prefix charge or the new suffix length, including the pooled balance. -/
namespace KMST.History
open Growth Reassignment Support

def held (as : List View) (select : View → List Nat) (u : Nat) :=
  total (fun a => if u ∈ select a then a.base.width else 0) as

def original (as : List View) := held as (fun a => a.base.alive)
def stable (as : List View) := held as (fun a => a.base.outside)
def revised (as : List View) (v : Nat) := held as (View.fresh v)

def relevant (as : List View) (v u : Nat) :=
  total (fun a => if u = a.owner v then a.base.width else 0) as

def Ordered (as : List View) := as.Pairwise (fun a b => Precedes a.base b.base)
def Picks (as : List View) := ∀ a ∈ as, a.chosen ∈ a.base.inside

variable {as : List View} {a : View} {u v : Nat} {live : List Nat}

theorem original_eq (as : List View) (u : Nat) :
    original as u = stable as u + old (windows as) u := by
  rw [original,stable,old,held,held,windows,total_map,← total_add]
  apply total_congr
  intro a _
  simp only [View.window,Stage.inside,List.mem_filter,outside_iff]
  cases h : a.base.hit u <;> by_cases mem : u ∈ a.base.alive <;>
    simp [mem,Rat.add_zero,Rat.zero_add]

theorem revised_eq (ok : Picks as) (v u : Nat) :
    revised as v u = stable as u + relevant as v u := by
  rw [revised,stable,held,held,relevant,← total_add]
  apply total_congr
  intro a ha
  have ne : a.owner v ∉ a.base.outside := by simp [outside_iff,owner_hit (ok _ ha)]
  by_cases eq : u = a.owner v
  · subst u;simp [View.fresh,ne,Rat.zero_add]
  · simp [View.fresh,eq,Rat.add_zero]

theorem relevant_eq (ok : Picks as) (order : Ordered as)
    (persist : ∀ a ∈ as, live ⊆ a.base.alive) (mem : Involved as live v) (u : Nat) :
    relevant as v u = actual (windows as) (elapsed (windows as)) v u := by
  induction as with
  | nil => simp only [relevant,actual,windows,elapsed,entry,prior,before,List.map_nil,
      List.takeWhile_nil,total];split <;> grind
  | cons a as ih =>
    obtain ⟨chosen,picks⟩ := List.forall_mem_cons.mp ok
    obtain ⟨earlier,tail⟩ := List.pairwise_cons.mp order
    obtain ⟨cur,rest⟩ := List.forall_mem_cons.mp persist
    have liveA : v ∈ a.base.alive := by
      rcases mem with yes|⟨b,hb,yes⟩
      · exact cur yes
      have alive := (List.mem_filter.mp yes).1
      rcases List.mem_cons.mp hb with rfl|hb
      · exact alive
      · exact (earlier b hb).1 alive
    by_cases hit : a.base.hit v = true
    · have inside : v ∈ a.window.reps := List.mem_filter.mpr ⟨liveA,hit⟩
      have all : ∀ b ∈ a::as, b.owner v = v := by
        intro b hb
        rcases List.mem_cons.mp hb with rfl|hb
        · simp [View.owner,hit]
        · simp [View.owner,(earlier _ hb).2 _ hit]
      have emp : before (windows (a::as)) v = [] := by simp [windows,before,inside]
      rw [actual,entry,prior,emp,total,total]
      unfold relevant
      split
      · rename_i eq
        subst u
        rw [elapsed,windows,total_map]
        have e : ∀ t : Rat, t - 0 = t := by intro t;grind
        rw [e]
        apply total_congr
        intro b hb;rw [all b hb,if_pos rfl];rfl
      · apply total_zero
        intro b hb
        rw [all b hb,if_neg (by grind)]
    · have outside : v ∉ a.window.reps := fun h => hit (List.mem_filter.mp h).2
      have child : Involved as live v := by
        rcases mem with yes|⟨b,hb,yes⟩
        · exact Or.inl yes
        exact Or.inr ⟨b,(List.mem_cons.mp hb).resolve_left (by intro eq;subst b;contradiction),yes⟩
      have eq := ih picks tail rest child
      have ne : v ≠ a.chosen := by intro e;rw [e] at outside;exact outside chosen
      have pre : before (windows (a::as)) v = a.window :: before (windows as) v := by
        simp [windows,before,outside]
      have add : elapsed (windows (a::as)) = a.base.width + elapsed (windows as) := rfl
      rw [actual,add,prior,entry,pre,total,total,relevant,total]
      rw [actual,entry,prior,relevant] at eq
      have own : a.owner v = a.chosen := if_neg hit
      rw [own,eq]
      by_cases same : v = u
      · subst u
        simp only [if_neg ne,View.window]
        grind
      · simp only [if_neg same,View.window]

end KMST.History
