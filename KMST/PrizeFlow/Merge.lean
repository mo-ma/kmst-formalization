import KMST.PrizeFlow.Cash

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Both ordinary edges and additional endpoint identifications merge
a family of current components. Only endpoint components are affected,
even when a purchased path has other internal vertices. -/
namespace KMST.PrizeFlow
open Growth

structure Set where
  seed : Nat
  rest : List Nat

def Set.nodes (E : Set) := E.seed :: E.rest
def Set.valid (E : Set) (i : Input) := E.nodes ⊆ i.vertices
def hit (s : Cash) (E : Set) := touches s E.nodes
def reaches (i : Input) (s : Cash) (E : Set) := hit s E i.root
def target (i : Input) (s : Cash) (E : Set) :=
  if reaches i s E then i.root else s.color E.seed

def pool (i : Input) (s : Cash) (E : Set) (b : Rat) := value i s (hit s E) + b
def frozen (i : Input) (s : Cash) (E : Set) (b : Rat) :=
  if reaches i s E then pool i s E b else 0
def retained (i : Input) (s : Cash) (E : Set) (b : Rat) :=
  if reaches i s E then 0 else pool i s E b

def merge (i : Input) (s : Cash) (E : Set) (b : Rat) : Cash where
  color u := if hit s E u then target i s E else s.color u
  funds u := if hit s E u then
      (if u = target i s E then retained i s E b else 0)
    else s.funds u

def overlap (s : Cash) (E : Set) (us : List Nat) := us.any (hit s E)

variable {i : Input} {E : Set} {s : Cash} {v u : Nat} {b : Rat} {us : List Nat}

theorem endpoint (s : Cash) (h : u ∈ E.nodes) : hit s E u = true :=
  touches_iff.mpr ⟨u,h,rfl⟩

theorem Regular.target_mem (ok : Regular i s) (valid : E.valid i) :
    target i s E ∈ i.vertices := by
  unfold target;split
  · exact List.mem_range.mpr i.validRoot
  · exact ok.index _ (valid List.mem_cons_self)

theorem Regular.hit_color (ok : Regular i s) (E : Set) (u : Nat) :
    hit s E (s.color u) = hit s E u := touches_same _ (ok.stable _)

theorem Regular.target_hit (ok : Regular i s) {j : Input} (E : Set) :
    hit s E (target j s E) = true := by
  unfold target;split
  · exact (by assumption : reaches j s E = true)
  · rw [ok.hit_color];exact endpoint s List.mem_cons_self

theorem Regular.merged (ok : Regular i s) (i : Input) (E : Set) (b : Rat) (u v : Nat) :
    (merge i s E b).color u = (merge i s E b).color v ↔
      s.color u = s.color v ∨ (hit s E u = true ∧ hit s E v = true) := by
  have hu := ok.hit_color E u
  have hv := ok.hit_color E v
  have ht := ok.target_hit (j := i) E
  simp only [merge]
  grind

theorem Regular.merge (ok : Regular i s) (valid : E.valid i) (nn : 0 ≤ b) :
    Regular i (PrizeFlow.merge i s E b) := by
  have ht := ok.target_hit (j := i) E
  have funds : 0 ≤ value i s (hit s E) := by
    apply total_nonneg;intro u hu;split
    · exact ok.nn _ hu
    · exact Rat.le_refl
  have cap : 0 ≤ retained i s E b := by unfold retained pool;split <;> grind
  constructor
  · intro u hu
    simp only [PrizeFlow.merge];split
    · exact ok.target_mem valid
    · exact ok.index _ hu
  · intro u
    simp only [PrizeFlow.merge]
    cases h : hit s E u <;> simp [ht,ok.hit_color,h,ok.stable]
  · cases h : hit s E i.root <;> simp [PrizeFlow.merge,target,reaches,h,ok.rooted]
  · cases h : hit s E i.root <;>
      simp [PrizeFlow.merge,retained,reaches,h,ok.empty]
  · intro u hu
    have := ok.nn _ hu
    simp only [PrizeFlow.merge];grind
  · intro u h
    simp only [PrizeFlow.merge] at h ⊢
    split
    · split <;> grind
    · apply ok.stored;grind

theorem Regular.touch_merge (ok : Regular i s) (E : Set) (b : Rat)
    (us : List Nat) (u : Nat) :
    touches (PrizeFlow.merge i s E b) us u =
      (if hit s E u then overlap s E us else touches s us u) := by
  rw [Bool.eq_iff_iff,touches_iff]
  cases h : hit s E u with
  | false => simp [ok.merged,touches_iff,h]
  | true =>
    simp only [ok.merged,↓reduceIte,overlap,List.any_eq_true]
    constructor
    · rintro ⟨v,hv,eq|both⟩
      · exact ⟨_,hv,(touches_same _ eq).trans h⟩
      · exact ⟨_,hv,both.1⟩
    · rintro ⟨v,hv,yes⟩
      exact ⟨v,hv,Or.inr ⟨yes,h⟩⟩

def apart (i : Input) (s : Cash) (E : Set) (us : List Nat) :=
  value i s (fun u => !hit s E u && touches s us u)

theorem Regular.available_merge (ok : Regular i s) (valid : E.valid i)
    (us : List Nat) (b : Rat) :
    available i (PrizeFlow.merge i s E b) us = apart i s E us +
      if overlap s E us then retained i s E b else 0 := by
  let t := target i s E
  let c := if overlap s E us then retained i s E b else 0
  have eq : total (fun v => if v = t then c else 0) i.vertices = c := by
    rw [History.once i.vertices List.nodup_range,if_pos (show t ∈ i.vertices from ok.target_mem valid)]
  change _ = _ + c
  rw [← eq,apart,value,available,value,← total_add]
  apply total_congr
  intro v _
  rw [ok.touch_merge]
  have ht := ok.target_hit (j := i) E
  simp only [PrizeFlow.merge,t,c]
  cases mem : hit s E v <;> simp <;> grind

theorem overlap_of_touch (hu : hit s E u = true) (hv : touches s us u = true) :
    overlap s E us = true := by
  obtain ⟨v,hv,eq⟩ := touches_iff.mp hv
  exact List.any_eq_true.mpr ⟨_,hv,(touches_same _ eq).trans hu⟩

theorem Regular.previous_le (ok : Regular i s) (E : Set) (us : List Nat) :
    available i s us ≤ apart i s E us + if overlap s E us then value i s (hit s E) else 0 := by
  cases h : overlap s E us with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,Rat.add_zero]
    have eq : available i s us = apart i s E us := by
      apply total_congr
      intro v _
      dsimp only
      by_cases hv : touches s us v = true
      · have no : hit s E v = false := by
          cases hh : hit s E v with
          | false => rfl
          | true => rw [overlap_of_touch hh hv] at h;contradiction
        simp [no,hv]
      · simp [hv]
    rw [eq];exact Rat.le_refl
  | true =>
    simp only [↓reduceIte,apart,available,value,← total_add]
    have le (xs : List Nat) (sub : xs ⊆ i.vertices) :
        total (fun u => if touches s us u then s.funds u else 0) xs ≤
        total (fun u => (if !hit s E u && touches s us u then s.funds u else 0) +
          (if hit s E u then s.funds u else 0)) xs := by
      induction xs with
      | nil => exact Rat.le_refl
      | cons v xs ih =>
        have := ok.nn _ (sub List.mem_cons_self)
        have := ih (List.cons_subset.mp sub).2
        rw [total,total]
        cases hit s E v <;> simp <;> grind
    exact le _ (List.Subset.refl _)

theorem Regular.bonus (ok : Regular i s) (valid : E.valid i) (us : List Nat) (b : Rat) :
    available i s us + (if overlap s E us then b else 0) ≤
      available i (PrizeFlow.merge i s E b) us +
        (if overlap s E us then frozen i s E b else 0) := by
  rw [ok.available_merge valid]
  have := ok.previous_le E us
  unfold frozen retained pool
  grind

/-- A closed vertex set is a union of current components. -/
def Closed (s : Cash) (us : List Nat) :=
  ∀ u v, s.color u = s.color v → v ∈ us → u ∈ us

theorem Closed.test (h : Closed s us) (u : Nat) : touches s us u = true ↔ u ∈ us := by
  rw [touches_iff]
  exact ⟨fun ⟨v,hv,eq⟩ => h _ _ eq.symm hv,fun hu => ⟨_,hu,rfl⟩⟩

theorem Closed.previous (h : Closed (merge i s E b) us) (ok : Regular i s) :
    Closed s us := fun u v eq => h _ _ ((ok.merged _ _ _ u v).mpr (Or.inl eq))

theorem Closed.unanimous (h : Closed (merge i s E b) us) (ok : Regular i s)
    (mem : hit s E u = true) : touches s us u = overlap s E us := by
  rw [Bool.eq_iff_iff,(h.previous ok).test,← h.test,ok.touch_merge,if_pos mem]

theorem Regular.exact_merge (ok : Regular i s) (valid : E.valid i)
    (h : Closed (PrizeFlow.merge i s E b) us) :
    available i s us + (if overlap s E us then b else 0) =
      available i (PrizeFlow.merge i s E b) us +
        (if i.root ∈ us then frozen i s E b else 0) := by
  have eq : available i s us = apart i s E us +
      (if overlap s E us then value i s (hit s E) else 0) := by
    unfold available apart value
    by_cases yes : overlap s E us = true
    · rw [if_pos yes,← total_add]
      apply total_congr
      intro v _
      dsimp only
      by_cases hv : hit s E v = true
      · simp [hv,h.unanimous ok hv,yes,Rat.zero_add]
      · simp [hv,Rat.add_zero]
    · rw [if_neg yes,Rat.add_zero]
      apply total_congr
      intro v _
      dsimp only
      by_cases hv : hit s E v = true
      · simp [hv,h.unanimous ok hv,yes]
      · simp [hv]
  have reach : reaches i s E = true → (i.root ∈ us ↔ overlap s E us = true) := by
    intro hr;rw [← (h.previous ok).test,h.unanimous ok hr]
  rw [eq,ok.available_merge valid]
  unfold frozen retained pool
  grind

end KMST.PrizeFlow
