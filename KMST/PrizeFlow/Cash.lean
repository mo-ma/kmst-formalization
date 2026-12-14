import KMST.History.Pool
import KMST.Growth.Upper

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A partition indexed by one vertex of each component. Only these
indices carry balances. The root remains its own index, with frozen
funds recorded separately. -/
namespace KMST.PrizeFlow
open Growth

structure Cash where
  color : Nat → Nat
  funds : Nat → Rat

structure Regular (i : Input) (s : Cash) : Prop where
  index : ∀ v ∈ i.vertices, s.color v ∈ i.vertices
  stable : ∀ v, s.color (s.color v) = s.color v
  rooted : s.color i.root = i.root
  empty : s.funds i.root = 0
  nn : ∀ v ∈ i.vertices, 0 ≤ s.funds v
  stored : ∀ v, s.color v ≠ v → s.funds v = 0

def start (p : Nat → Rat) : Cash := ⟨id,p⟩
def cell (s : Cash) (v : Nat) : Site :=
  ⟨fun w => s.color w == s.color v,v,by simp⟩
def touches (s : Cash) (us : List Nat) (v : Nat) := us.any (cell s v).side
def value (i : Input) (s : Cash) (P : Nat → Bool) :=
  total (fun v => if P v then s.funds v else 0) i.vertices
def available (i : Input) (s : Cash) (us : List Nat) := value i s (touches s us)

def paying (i : Input) (s : Cash) := i.vertices.filter (fun v => decide (0 < s.funds v))
def team (i : Input) (s : Cash) := i.root :: paying i s
def group (i : Input) (s : Cash) := (team i s).map (cell s)
def spend (s : Cash) (d : Rat) : Cash :=
  {s with funds := fun v => if 0 < s.funds v then s.funds v - d else 0}

variable {i : Input} {s : Cash} {v u : Nat} {d : Rat} {us : List Nat}

theorem regular_start {p : Nat → Rat} (h : p i.root = 0) (nn : ∀ v ∈ i.vertices, 0 ≤ p v) :
    Regular i (start p) :=
  ⟨fun _ hv => hv,fun _ => rfl,rfl,h,nn,fun _ ne => False.elim (ne rfl)⟩

theorem touches_iff : touches s us v = true ↔ ∃ w ∈ us, s.color w = s.color v := by
  simp [touches,cell]

theorem touches_same (us : List Nat) (eq : s.color u = s.color v) :
    touches s us u = touches s us v := by simp [touches,cell,eq]

theorem available_start {p : Nat → Rat} (nd : us.Nodup) (sub : us ⊆ i.vertices) :
    available i (start p) us = total p us := by
  have eq : touches (start p) us = History.inside us := by
    funext u
    rw [Bool.eq_iff_iff,touches_iff]
    simp [History.inside,start]
  rw [available,eq,value]
  exact (History.restrict_sum List.nodup_range nd
    (f := fun v => if v ∈ i.vertices then p v else 0)
    (fun v h => if_neg h) |>.trans (by
      apply total_congr
      intro v _
      split
      · rename_i h
        rw [if_pos (sub (of_decide_eq_true h))];rfl
      · rfl)).symm.trans (total_congr (fun v hv => if_pos (sub hv)))

theorem Regular.team_mem (ok : Regular i s) (h : u ∈ team i s) :
    u ∈ i.vertices ∧ s.color u = u := by
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨List.mem_range.mpr i.validRoot,ok.rooted⟩
  obtain ⟨hu,pos⟩ := List.mem_filter.mp h
  refine ⟨hu,?_⟩
  by_cases e : s.color u = u
  · exact e
  have := ok.stored _ e
  have pos' : 0 < s.funds u := of_decide_eq_true pos
  grind

theorem Regular.team_nd (ok : Regular i s) : (team i s).Nodup := by
  exact List.nodup_cons.mpr ⟨by simp [paying,ok.empty],List.nodup_range.sublist List.filter_sublist⟩

def Affordable (i : Input) (s : Cash) (d : Rat) :=
  0 ≤ d ∧ ∀ v ∈ paying i s, d ≤ s.funds v

theorem Regular.spend (ok : Regular i s) (time : Affordable i s d) :
    Regular i (PrizeFlow.spend s d) := by
  refine ⟨ok.index,ok.stable,ok.rooted,by simp [PrizeFlow.spend,ok.empty],?_,?_⟩
  · intro u hu
    simp only [PrizeFlow.spend];split
    · rename_i yes
      have := time.2 _ (List.mem_filter.mpr ⟨hu,decide_eq_true yes⟩)
      grind
    · exact Rat.le_refl
  · intro v ne
    simp [PrizeFlow.spend,ok.stored v ne]

theorem filter_total {α : Type} (p : α → Bool) (f : α → Rat) (xs : List α) :
    total f (xs.filter p) = total (fun a => if p a then f a else 0) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.filter_cons,total]
    split
    · rw [total,ih]
    · rw [ih,Rat.zero_add]

theorem Regular.rate_eq (ok : Regular i s) (us : List Nat) :
    rate (group i s) (meets i us) =
      total (fun v => if 0 < s.funds v then (if touches s us v then 1 else 0) else 0) i.vertices := by
  rw [rate,group,total_map,team,total]
  have root : meets i us (cell s i.root) = false := by simp [meets,nonroot,cell]
  simp only [root,Bool.false_eq_true,↓reduceIte,Rat.zero_add]
  rw [paying,filter_total]
  apply total_congr
  intro v hv
  dsimp only
  by_cases h : 0 < s.funds v
  · have label := (ok.team_mem (u := v) (List.mem_cons_of_mem _
      (List.mem_filter.mpr ⟨hv,decide_eq_true h⟩))).2
    have ne : i.root ≠ v := by intro eq;subst v;have := ok.empty;grind
    have yes : nonroot i (cell s v) = true := by simp [nonroot,cell,ok.rooted,label,ne]
    simp [meets,yes,h,touches]
  · simp [h]

theorem Regular.spending (ok : Regular i s) (us : List Nat) (d : Rat) :
    available i (PrizeFlow.spend s d) us + d * rate (group i s) (meets i us) = available i s us := by
  rw [available,available,value,value,ok.rate_eq,← total_mul,← total_add]
  apply total_congr
  intro v hv
  have := ok.nn v hv
  change (if touches s us v then (if 0 < s.funds v then s.funds v - d else 0) else 0) +
    d * (if 0 < s.funds v then (if touches s us v then 1 else 0) else 0) =
    (if touches s us v then s.funds v else 0)
  grind

end KMST.PrizeFlow
