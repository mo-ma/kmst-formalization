import KMST.Boost.Score

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

variable {f g : Nat → Bool} {q : Site} {d : Rat} {ws : List Nat}

structure Best (i j : Input) (v : Rat) (T : Trace) (vs us : List Nat) : Prop where
  sub : us ⊆ vs
  opt : ∀ f, Stable T f → ∀ ws, ws ⊆ vs → (∀ w ∈ ws, f w = true) →
    profit i j v T ws ≤ profit i j v T (us.filter f)

def update (i j : Input) (v : Rat) (T : Trace) (q : Site) (d : Rat) (us : List Nat) :=
  if profit i j v ((q,d)::T) (us.filter q.side) < 0 then us.filter (fun u => !q.side u)
  else us

theorem update_sub (i j : Input) (v : Rat) (T : Trace) (q : Site) (d : Rat) (us : List Nat) :
    update i j v T q d us ⊆ us := by
  unfold update;split
  · exact List.filter_sublist.subset
  · exact fun _ x => x

theorem update_out (i j : Input) (v : Rat) (T : Trace) (q : Site) (d : Rat)
    (us : List Nat) (f : Nat → Bool) :
    ((update i j v T q d us).filter f).filter (fun u => !q.side u) =
      us.filter (fun u => !q.side u && f u) := by
  unfold update
  split
  · rw [List.filter_filter,List.filter_filter]
    apply List.filter_congr
    intro u _
    cases q.side u <;> cases f u <;> rfl
  · rw [List.filter_filter]

theorem update_in (i j : Input) (v : Rat) (T : Trace) (q : Site) (d : Rat)
    (us : List Nat) :
    profit i j v ((q,d)::T) ((update i j v T q d us).filter q.side) =
      max 0 (profit i j v ((q,d)::T) (us.filter q.side)) := by
  unfold update
  split
  · have eq : (us.filter (fun u => !q.side u)).filter q.side = [] := by
      rw [List.filter_filter]
      apply List.filter_eq_nil_iff.mpr
      intro u _
      cases q.side u <;> decide
    rw [eq,profit_nil,Rat.max_def];split <;> grind
  · rw [Rat.max_def];split <;> grind

theorem Best.inner (best : Best i j v T vs us) (st : Stable T q.side)
    (nn : 0 ≤ d) (sub : ws ⊆ vs) (inside : ∀ w ∈ ws, q.side w = true) :
    profit i j v ((q,d)::T) ws ≤
      profit i j v ((q,d)::T) ((update i j v T q d us).filter q.side) := by
  rw [update_in]
  have cap := best.opt _ st ws sub inside
  cases ws with
  | nil => rw [profit_nil,Rat.max_def];split <;> grind
  | cons w ws =>
    have hit : discount j (us.filter q.side) q = true → discount j (w::ws) q = true :=
      fun h => Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp h).1,
        List.any_eq_true.mpr ⟨w,List.mem_cons_self,inside w List.mem_cons_self⟩⟩
    rw [profit_step,profit_step,Rat.max_def]
    split <;> split <;> split <;> grind

theorem outside_step (i j : Input) (v : Rat) (T : Trace) (d : Rat)
    (avoid : ∀ w ∈ ws, q.side w = false) :
    profit i j v ((q,d)::T) ws = profit i j v T ws := by
  have no : ¬ discount j ws q = true := by
    intro yes
    obtain ⟨w,hw,hit⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp yes).2
    rw [avoid _ hw] at hit;contradiction
  rw [profit_step,if_neg no];grind

theorem Best.inner_mask (best : Best i j v T vs us) (st : Stable T q.side)
    (nn : 0 ≤ d) (sub : ws ⊆ vs) (yes : ∀ w ∈ ws, f w = true)
    (mask : ∀ u w, q.side u = true → q.side w = true → f u = f w) :
    profit i j v ((q,d)::T) (ws.filter q.side) ≤
      profit i j v ((q,d)::T) (((update i j v T q d us).filter f).filter q.side) := by
  have eq (xs : List Nat) : (xs.filter f).filter q.side =
      if f q.owner then xs.filter q.side else [] := by
    rw [List.filter_filter]
    split
    · apply List.filter_congr;intro w _
      cases h : q.side w with
      | false => rfl
      | true => rw [mask _ _ h q.own];simp_all
    · apply List.filter_eq_nil_iff.mpr
      intro w _ h
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
      rw [mask _ _ a q.own] at b;contradiction
  rw [eq]
  split
  · exact best.inner st nn (List.Subset.trans List.filter_sublist.subset sub)
      (fun _ hw => (List.mem_filter.mp hw).2)
  · have empty : ws.filter q.side = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro w hw h
      have := yes w hw
      rw [mask _ _ h q.own] at this;contradiction
    rw [empty];exact Rat.le_refl

theorem Best.step (best : Best i j v T vs us) (st : Stable T q.side) (nn : 0 ≤ d) :
    Best i j v ((q,d)::T) vs (update i j v T q d us) := by
  refine ⟨List.Subset.trans (update_sub _ _ _ _ _ _ _) best.sub,?_⟩
  intro f sf ws sub yes
  have fs : Stable T f := fun a h => sf a (List.mem_cons_of_mem _ h)
  have ss : Stable ((q,d)::T) q.side := by
    intro a ha u w x y
    rcases List.mem_cons.mp ha with rfl|mem
    · exact x.trans y.symm
    · exact st a mem u w x y
  have inner := best.inner_mask st nn sub yes (sf (q,d) List.mem_cons_self)
  have outer := best.opt _ (st.not.and fs) (ws.filter (fun u => !q.side u))
    (List.Subset.trans List.filter_sublist.subset sub)
    (fun w hw => Bool.and_eq_true_iff.mpr ⟨(List.mem_filter.mp hw).2,yes _ (List.mem_filter.mp hw).1⟩)
  rw [profit_split i j v ws ss,profit_split i j v ((update i j v T q d us).filter f) ss,update_out]
  rw [outside_step i j v T d (q := q) (ws := ws.filter (fun u => !q.side u)) (by simp),
      outside_step i j v T d (q := q) (ws := us.filter (fun u => !q.side u && f u))
        (by simp;grind)]
  grind

end KMST.Boost
