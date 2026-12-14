import KMST.History.Candidates

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Provisional representatives are selected backwards. Keep the next
representative if already present, otherwise take the first available
one. Before the selected suffix starts, this rule charges only old
intervals and never brings a retired representative back. -/
namespace KMST.History

structure Stage where
  width : Rat
  alive : List Nat
  hit : Nat → Bool

def Stage.inside (s : Stage) := s.alive.filter s.hit
def Stage.outside (s : Stage) := s.alive.filter (fun u => !s.hit u)

def Precedes (a b : Stage) :=
  b.alive ⊆ a.alive ∧ ∀ u, a.hit u = true → b.hit u = true

def Suitable (s : Stage) := 0 ≤ s.width ∧ s.alive.Nodup ∧ s.inside ≠ []

structure View where
  base : Stage
  chosen : Nat

def View.window (a : View) : Window := ⟨a.base.width,a.base.inside,a.chosen⟩

def pick (s : Stage) (tail : List View) : Nat :=
  match tail with
  | [] => s.inside.headD 0
  | b::_ => if b.chosen ∈ s.inside then b.chosen else s.inside.headD 0

def annotate : List Stage → List View
  | [] => []
  | s::ss =>
    let bs := annotate ss
    ⟨s,pick s bs⟩::bs

def windows (as : List View) := as.map View.window
def View.owner (v : Nat) (a : View) := if a.base.hit v then v else a.chosen
def View.fresh (v : Nat) (a : View) := a.owner v :: a.base.outside

def Present (as : List View) (v : Nat) :=
  ∀ a ∈ as, v ∈ a.base.alive ∨ a.base.hit v = true

def Involved (as : List View) (live : List Nat) (v : Nat) :=
  v ∈ live ∨ ∃ a ∈ as, v ∈ a.base.inside

instance (as : List View) (live : List Nat) (v : Nat) : Decidable (Involved as live v) := by
  unfold Involved;infer_instance

variable {s : Stage} {ss : List Stage} {as : List View} {a b : View} {v u : Nat}
  {vs live : List Nat}

theorem base_eq (ss : List Stage) : (annotate ss).map View.base = ss := by
  induction ss with
  | nil => rfl
  | cons s ss ih => rw [annotate,List.map_cons,ih]

theorem picked (ok : Suitable s) (tail : List View) : pick s tail ∈ s.inside := by
  have mem : s.inside.headD 0 ∈ s.inside := by
    have h := ok.2.2
    cases eq : s.inside with
    | nil => contradiction
    | cons => exact List.mem_cons_self
  cases tail with
  | nil => exact mem
  | cons b bs =>
    rw [pick];split
    · assumption
    · exact mem

theorem chosen (ok : ∀ s ∈ ss, Suitable s) (ha : a ∈ annotate ss) :
    a.chosen ∈ a.base.inside := by
  induction ss with
  | nil => contradiction
  | cons s ss ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp ok
    rw [annotate] at ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact picked h _
    · exact ih t ha

theorem comparable (order : as.Pairwise (fun a b => Precedes a.base b.base))
    (ha : a ∈ as) (hb : b ∈ as) : Precedes a.base b.base ∨ Precedes b.base a.base := by
  induction as with
  | nil => contradiction
  | cons c cs ih =>
    obtain ⟨head,rest⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp ha with rfl|ha₁ <;> rcases List.mem_cons.mp hb with rfl|hb₁
    · exact Or.inl ⟨List.Subset.refl _,fun _ h => h⟩
    · exact Or.inl (head _ hb₁)
    · exact Or.inr (head _ ha₁)
    · exact ih rest ha₁ hb₁

theorem present (order : as.Pairwise (fun a b => Precedes a.base b.base))
    (persist : ∀ a ∈ as, live ⊆ a.base.alive)
    (mem : Involved as live v) : Present as v := by
  intro a ha
  rcases mem with current|⟨b,hb,inside⟩
  · exact Or.inl (persist a ha current)
  obtain ⟨alive,hit⟩ := List.mem_filter.mp inside
  rcases comparable order ha hb with ab|ba
  · exact Or.inl (ab.1 alive)
  · exact Or.inr (ba.2 _ hit)

theorem clean (ok : ∀ s ∈ ss, Suitable s)
    (cover : ∀ a ∈ annotate ss, a.base.inside ⊆ vs) : Clean (windows (annotate ss)) vs := by
  intro w hw
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
  have h : a.base ∈ ss := by rw [← base_eq ss];exact List.mem_map.mpr ⟨_,ha,rfl⟩
  obtain ⟨nn,nd,_⟩ := ok _ h
  exact ⟨nn,nd.sublist List.filter_sublist,cover a ha,chosen ok ha⟩

theorem owner_hit (ha : a.chosen ∈ a.base.inside) (v : Nat) :
    a.base.hit (a.owner v) = true := by
  unfold View.owner;split
  · assumption
  · exact (List.mem_filter.mp ha).2

theorem outside_iff : u ∈ s.outside ↔ u ∈ s.alive ∧ s.hit u = false := by
  simp [Stage.outside]

theorem fresh_nodup (ha : a.chosen ∈ a.base.inside) (nd : a.base.alive.Nodup) (v : Nat) :
    (a.fresh v).Nodup := by
  exact List.nodup_cons.mpr ⟨by simp [outside_iff,owner_hit ha],nd.sublist List.filter_sublist⟩

theorem continuation (order : Precedes a.base b.base) (hb : b.chosen ∈ b.base.inside)
    (keep : b.chosen ∈ a.base.inside → a.chosen = b.chosen)
    (alive : v ∈ a.base.alive ∨ a.base.hit v = true) : b.fresh v ⊆ a.fresh v := by
  have outside (u : Nat) (hu : u ∈ b.base.outside) : u ∈ a.base.outside := by
    obtain ⟨mem,no⟩ := outside_iff.mp hu
    refine outside_iff.mpr ⟨order.1 mem,?_⟩
    cases h : a.base.hit u with
    | false => rfl
    | true => rw [order.2 _ h] at no;contradiction
  refine List.cons_subset.mpr ⟨?_,fun u hu => List.mem_cons_of_mem _ (outside u hu)⟩
  by_cases before : a.base.hit v = true
  · simp [View.fresh,View.owner,before,order.2 _ before]
  have hv := alive.resolve_right before
  by_cases now : b.base.hit v = true
  · rw [View.owner,if_pos now]
    exact List.mem_cons_of_mem _ (outside_iff.mpr ⟨hv,by simp_all⟩)
  have old := order.1 (List.mem_filter.mp hb).1
  rw [View.owner,if_neg now]
  cases h : a.base.hit b.chosen with
  | false => exact List.mem_cons_of_mem _ (outside_iff.mpr ⟨old,h⟩)
  | true =>
    have eq := keep (List.mem_filter.mpr ⟨old,h⟩)
    exact List.mem_cons.mpr (Or.inl (by simp [View.owner,before,eq]))

theorem intervals (ok : ∀ s ∈ ss, Suitable s) (order : ss.Pairwise Precedes)
    (alive : Present (annotate ss) v) :
    (annotate ss).Pairwise (fun a b => b.fresh v ⊆ a.fresh v) := by
  induction ss with
  | nil => exact .nil
  | cons s ss ih =>
    obtain ⟨_,rest⟩ := List.forall_mem_cons.mp ok
    obtain ⟨earlier,tail⟩ := List.pairwise_cons.mp order
    rw [annotate] at alive ⊢
    have sub := ih rest tail (fun b hb => alive _ (List.mem_cons_of_mem _ hb))
    refine List.pairwise_cons.mpr ⟨?_,sub⟩
    have ha := alive _ List.mem_cons_self
    generalize eq : annotate ss = bs at sub ⊢
    cases bs with
    | nil => simp
    | cons b bs =>
      have hb : b ∈ annotate ss := by rw [eq];exact List.mem_cons_self
      have base : b.base ∈ ss := by rw [← base_eq ss];exact List.mem_map.mpr ⟨_,hb,rfl⟩
      have link : b.fresh v ⊆ (View.mk s (pick s (b::bs))).fresh v :=
        continuation (earlier b.base base) (chosen rest hb)
          (fun mem => by simp [pick,mem]) ha
      exact List.forall_mem_cons.mpr ⟨link,fun _ h =>
        List.Subset.trans (List.rel_of_pairwise_cons sub h) link⟩

theorem always_selected (alive : Present as v) (ha : a ∈ as) : v ∈ a.fresh v := by
  cases eq : a.base.hit v with
  | true => simp [View.fresh,View.owner,eq]
  | false =>
    have mem := (alive _ ha).resolve_right (by simp [eq])
    exact List.mem_cons_of_mem _ (outside_iff.mpr ⟨mem,eq⟩)

end KMST.History
