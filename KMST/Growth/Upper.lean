import KMST.Growth.Active

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The ordinary upper bound of §3.2 for an actual execution, including
the deduction of all funds of omitted vertices. -/
namespace KMST.Growth
section
variable [funding : Funding]

def fullLoad (t : Trace) (es : List Edge) := load t (fun _ => true) es

theorem fullLoad_extend (t : Trace) (es : List Edge) (ss : List Site) (dt : Rat) :
    fullLoad (extend t ss dt) es = fullLoad t es + dt * degreeRate ss es := by
  unfold fullLoad degreeRate
  induction ss with
  | nil => simp [extend,total,Rat.mul_zero,Rat.add_zero]
  | cons a ss ih =>
    change load ((a,dt) :: extend t ss dt) _ es = _
    rw [load_cons,ih,total]
    simp only [if_true]; grind

theorem fullLoad_eq {t : Trace} {es : List Edge}
    (tight : ∀ e ∈ es, mass t (crosses e) = e.weight) :
    fullLoad t es = total Edge.weight es := by
  apply total_congr
  intro e he
  simpa using tight e he

variable {i : Input}

theorem phases_mono (i : Input) (n : Nat) (s : State) :
    s.phases ⊆ (iterate i n s).phases := by
  induction n generalizing s with
  | zero => exact List.Subset.refl _
  | succ n ih =>
    rw [iterate]
    cases next i s with
    | none => exact List.Subset.refl _
    | some b =>
      apply List.Subset.trans _ (ih (step i s b))
      exact fun _ h => List.mem_cons_of_mem _ h

theorem pruned_charge (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices) :
    (pruned i).cost ≤ 2 * mass (run i).trace (meets i (pruned i).vertices) := by
  let es := (pruned i).edges
  let Q := meets i (pruned i).vertices
  have stepBound (s : State) (ok : Invariant i s) (b : Alarm) (ev : next i s = some b)
      (hp : current i s b ∈ (run i).phases)
      (le : fullLoad s.trace es ≤ 2 * mass s.trace Q) :
      fullLoad (step i s b).trace es ≤ 2 * mass (step i s b).trace Q := by
    have dt := (event_spec ok.dual ev).2.1
    simp only [step,fullLoad_extend,mass_extend]
    by_cases zero : b.time = 0
    · rw [zero];grind
    have pos : 0 < b.time := by grind
    have degree : degreeRate (batch i s) es ≤ 2 * rate (batch i s) Q :=
      active_degree conn valid ok hp pos
    have := Rat.mul_le_mul_of_nonneg_left degree dt
    grind
  have loop (n : Nat) (s : State) (ok : Invariant i s) (fin : iterate i n s = run i)
      (le : fullLoad s.trace es ≤ 2 * mass s.trace Q) :
      fullLoad (run i).trace es ≤ 2 * mass (run i).trace Q := by
    induction n generalizing s with
    | zero => rw [← fin]; exact le
    | succ n ih =>
      rw [iterate] at fin
      cases ev : next i s with
      | none => rw [ev] at fin;rw [← fin];exact le
      | some b =>
        rw [ev] at fin
        have hp : current i s b ∈ (run i).phases := by
          rw [← fin]
          exact phases_mono i n (step i s b) List.mem_cons_self
        exact ih _ (ok.stepInv ev) fin (stepBound s ok b ev hp le)
  have tight : ∀ e ∈ es, mass (run i).trace (crosses e) = e.weight := by
    intro e he
    exact ((run_spec i).1.tight e ((prune_spec conn valid).1.edges.subset he)).2.2
  have start : fullLoad initial.trace es ≤ 2 * mass initial.trace Q := by
    rw [fullLoad,initial,load_nil]; simp only [mass,total];grind
  have le := loop _ initial (inv_start i) rfl start
  rw [fullLoad_eq tight] at le
  exact le

theorem paid_once (i : Input) (s : Site) (d : Rat) (vs : List Nat) (nd : vs.Nodup) :
    total (fun v => if owner i v s then d else 0) vs =
    if nonroot i s && decide (s.owner ∈ vs) then d else 0 := by
  induction vs with
  | nil => simp [total]
  | cons v vs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [total,ih tail]
    cases hn : nonroot i s <;> by_cases eq : s.owner = v <;>
      simp [owner,hn,eq,fresh,Rat.add_zero,Rat.zero_add]

theorem charge_exclusion {t : Trace} {vs us : List Nat} (positive : Nonneg t) (nd : us.Nodup)
    (no : ∀ x ∈ t, x.1.owner ∈ us → vs.any x.1.side = false) :
    mass t (meets i vs) + total (fun v => mass t (owner i v)) us ≤ mass t (nonroot i) := by
  induction t with
  | nil =>
    have zero : total (fun v => mass [] (owner i v)) us = 0 := total_zero (fun _ _ => rfl)
    rw [zero,Rat.add_zero]; exact Rat.le_refl
  | cons x t ih =>
    obtain ⟨s,d⟩ := x
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp no
    change s.owner ∈ us → vs.any s.side = false at head
    obtain ⟨pos,rest⟩ := List.forall_mem_cons.mp positive
    change 0 ≤ d at pos
    have := ih rest tail
    simp only [mass_cons,total_add,paid_once i s d us nd]
    unfold meets at this ⊢
    by_cases nr : nonroot i s = true <;> by_cases h : s.owner ∈ us <;>
      by_cases hm : vs.any s.side = true <;> simp [nr,h,hm] <;> grind

end

variable {i : Input} {s : State} {v : Nat}

theorem omitted_funds (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices) :
    mass (run i).trace (meets i (pruned i).vertices) ≤
    lower i (run i).trace (pruned i).vertices.length := by
  have ok := (prune_spec conn valid).1
  obtain ⟨us,perm⟩ := ok.vertices.exists_perm_append
  have nd : (raw i).vertices.Nodup := List.nodup_range
  obtain ⟨_,distinct,dis⟩ := List.nodup_append.mp (perm.nodup_iff.mp nd)
  have len : i.G.n - (pruned i).vertices.length = us.length := by
    have eq := perm.length_eq
    simp only [raw,Input.vertices,List.length_range,List.length_append] at eq
    omega
  have gone (v : Nat) (hv : v ∈ us) :
      mass (run i).trace (owner i v) = i.price ∧
      ∀ x ∈ (run i).trace, x.1.owner = v → (pruned i).vertices.any x.1.side = false := by
    have mem := perm.symm.subset (List.mem_append_right _ hv)
    have out : v ∉ (pruned i).vertices := fun h => dis v h v hv rfl
    obtain ⟨c,hc,hit,absent⟩ := ok.omitted v mem out
    obtain ⟨_,paid,inside⟩ := run_paid hc v mem hit
    refine ⟨paid,?_⟩
    intro x hx own
    apply List.any_eq_false.mpr
    intro u hu yes
    have eq := inside _ hx own _ yes
    rw [absent _ hu] at eq
    contradiction
  have bound := charge_exclusion (i := i) (t := (run i).trace) (vs := (pruned i).vertices)
    (run_spec i).1.dual.positive distinct (fun x hx hv => (gone _ hv).2 x hx rfl)
  have sum : total (fun v => mass (run i).trace (owner i v)) us =
      i.price * (us.length : Rat) := by
    rw [total_congr (g := fun _ => i.price) (fun v hv => (gone v hv).1)]
    clear bound gone perm distinct len dis
    induction us with
    | nil => simp [total,Rat.mul_zero]
    | cons u us ih => rw [total,ih,List.length_cons,Rat.natCast_add];grind
  unfold lower
  rw [len,← sum]
  grind

theorem ordinary_upper (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices) :
    (pruned i).cost ≤ 2 * lower i (run i).trace (pruned i).vertices.length := by
  have := pruned_charge conn valid
  have := omitted_funds conn valid
  grind

end KMST.Growth
