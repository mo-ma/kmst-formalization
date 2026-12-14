import KMST.Test.Memory

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth

variable {q : Scale} {G : Graph} {a b : Block} {u x y z : Nat} {bs ms cs : Chain}

theorem Relaxed.tail (r : Relaxed q G (a :: bs)) : Relaxed q G bs := by
  rw [Relaxed] at r;exact r.2.2

theorem Relaxed.suffix (r : Relaxed q G (ms ++ bs)) : Relaxed q G bs := by
  induction ms with
  | nil => exact r
  | cons _ _ ih => exact ih r.tail

theorem Relaxed.move (r : Relaxed q G bs) (conn : Connected G)
    (hx : x < G.n) (hz : z < G.n) (hy : y < G.n) :
    fare q G y bs x ≤ Metric.distance G x z + fare q G y bs z := by
  cases bs with
  | nil => exact Metric.triangle conn hx hz hy
  | cons a bs =>
    have le := Metric.triangle conn hx hz (blocks_spec (r.valid List.mem_cons_self)).1
    rw [fare,fare]
    grind

theorem far (h : fresh a (ms ++ b :: cs) = true) (hu : u ∈ a.ids) (hv : u ∈ b.ids) :
    window ≤ ms.length := by
  apply Nat.le_of_not_lt
  intro small
  have inside : b ∈ key (ms ++ b :: cs) := by
    have eq : window = ms.length + (window - ms.length) := by omega
    unfold key
    rw [eq,List.take_length_add_append]
    have pos : 0 < window - ms.length := by omega
    cases diff : window - ms.length with
    | zero => omega
    | succ => simp
  exact fresh_iff.mp h u hu (List.mem_flatMap.mpr ⟨_,inside,hv⟩)

theorem Failed.toll (f : Failed q G) (r : Relaxed q G (ms ++ b :: cs)) (x y : Nat) :
    ms.length * (2*q.upper) + (b.price q G + fare q G y cs b.dst) ≤
      fare q G y (ms ++ b :: cs) x := by
  induction ms generalizing x with
  | nil =>
    have nn := Metric.nonneg G x b.src
    simp only [List.nil_append,List.length_nil,fare];grind
  | cons a ms ih =>
    have le := ih r.tail a.dst
    have price := f.cost (r.valid List.mem_cons_self)
    have nn := Metric.nonneg G x a.src
    simp only [List.cons_append,List.length_cons,Rat.natCast_add,fare]
    grind

private theorem fee_arithmetic (s : Rat) (pos : 0 < s) (n : Nat) (hn : window ≤ n) :
    4*(multiplier*s) + 4*(multiplier*s) < n * (2*s) := by
  have gap : 4*multiplier+4*multiplier < (window : Rat)*2 := by
    unfold multiplier window
    rw [shifts_eq]
    have := resolution_rat
    grind
  have le := Rat.natCast_le_natCast.mpr hn
  have more : 4*multiplier+4*multiplier < (n : Rat)*2 := by grind
  have pay := Rat.mul_lt_mul_of_pos_right more pos
  rw [show 4*(multiplier*s) + 4*(multiplier*s) = (4*multiplier+4*multiplier)*s by grind,
    ← Rat.mul_assoc]
  exact pay

theorem Failed.jump (f : Failed q G) (h : Relaxed q G (a :: (ms ++ b :: cs)))
    (hu : u ∈ a.ids) (hv : u ∈ b.ids) (hx : x < G.n) (hy : y < G.n) :
    fare q G y cs x < fare q G y (a :: (ms ++ b :: cs)) x := by
  have tail := h.tail
  have rest := tail.suffix
  have endOk := rest.tail
  have ha := h.valid List.mem_cons_self
  have hb := rest.valid List.mem_cons_self
  have left := through f.conn ha (u := a.src) List.mem_cons_self
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hu))
  have right := through f.conn hb (v := b.dst) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))
    (List.mem_cons_of_mem _ List.mem_cons_self)
  have src := (blocks_spec ha).1
  have dst := (blocks_spec hb).2.1
  have mid := ((blocks_spec ha).2.2.1.mem _ hu).1
  have service := endOk.move f.conn hx dst hy
  have travel := Metric.triangle f.conn hx src dst
  have bridge := Metric.triangle f.conn src mid dst
  have one := f.original ha
  have two := f.original hb
  have pay := f.toll tail a.dst y
  have fresh : fresh a (ms ++ b :: cs) = true := by rw [Relaxed] at h;exact h.2.1
  have gap : fee q + fee q < (ms.length : Rat) * (2*q.upper) :=
    fee_arithmetic _ f.ok.1.2.2.1 _ (far fresh hu hv)
  rw [fare]
  grind

theorem ids_mono (sub : cs ⊆ bs) : ids cs ⊆ ids bs := by
  intro u hu
  obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp hu
  exact List.mem_flatMap.mpr ⟨a,sub ha,h⟩

theorem disjoint_fresh (dis : ∀ u ∈ a.ids, u ∉ ids bs) : fresh a bs = true := by
  apply fresh_iff.mpr
  exact fun _ hu mem => dis _ hu (ids_mono (List.take_sublist _ _).subset mem)

theorem Failed.repair (f : Failed q G) (r : Relaxed q G bs) (hy : y < G.n)
    (dup : ¬ (ids bs).Nodup) :
    ∃ cs, Relaxed q G cs ∧ cs ⊆ bs ∧ cs.length < bs.length ∧
      ∀ x, x < G.n → fare q G y cs x < fare q G y bs x := by
  induction bs with
  | nil => exact False.elim (dup (by simp [ids]))
  | cons a bs ih =>
    have ha := r.valid List.mem_cons_self
    by_cases share : ∃ u ∈ a.ids, u ∈ ids bs
    · obtain ⟨u,hu,mem⟩ := share
      obtain ⟨b,hb,hv⟩ := List.mem_flatMap.mp mem
      obtain ⟨ms,cs,rfl⟩ := List.append_of_mem hb
      refine ⟨cs,r.tail.suffix.tail,?_,?_,fun _ hx => f.jump r hu hv hx hy⟩
      · exact fun _ h => List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ h))
      · simp only [List.length_cons,List.length_append];omega
    · have dis (u : Nat) (h : u ∈ a.ids) : u ∉ ids bs := fun h' => share ⟨_,h,h'⟩
      have again : ¬ (ids bs).Nodup := by
        intro nd
        apply dup
        rw [ids,List.flatMap_cons]
        exact List.nodup_append.mpr ⟨(blocks_spec ha).2.2.1.nd,nd,
          fun _ hu _ hv eq => dis _ hu (eq ▸ hv)⟩
      obtain ⟨cs,ok,sub,short,price⟩ := ih r.tail again
      refine ⟨a :: cs,?_,List.cons_subset_cons _ sub,Nat.succ_lt_succ short,?_⟩
      · rw [Relaxed]
        exact ⟨ha,disjoint_fresh (fun _ hu hv => dis _ hu (ids_mono sub hv)),ok⟩
      · intro x _
        rw [fare,fare]
        have := price _ (blocks_spec ha).2.1
        grind

theorem Failed.unique (f : Failed q G) (hx : x < G.n) (hy : y < G.n) :
    (ids (bestRoute q G x y)).Nodup := by
  obtain ⟨ok,len,best⟩ := best_spec q G x y
  apply Classical.byContradiction
  intro dup
  obtain ⟨cs,r,_,short,le⟩ := f.repair ok hy dup
  have := best _ r (Nat.le_trans (Nat.le_of_lt short) len)
  have := le x hx
  grind

end KMST.Test
