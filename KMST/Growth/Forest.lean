import KMST.Growth.Termination
import KMST.Metric.Restore

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Count edges of the merger tree and of arbitrary induced forests.
Edges retain the orientation in which growth recorded them. -/
namespace KMST.Growth
variable [funding : Funding]

def internal (S : Nat → Bool) (e : Edge) := S e.u && S e.v
def Sparse (vs : List Nat) (es : List Edge) :=
  ∀ S : Nat → Bool, 0 < vs.countP S → es.countP (internal S) < vs.countP S

variable {G : Graph} {vs : List Nat} {es : List Edge} {i : Input}

theorem sparse_builds (b : Builds G vs es) : Sparse vs es := by
  intro S
  induction b with
  | start => exact fun h => h
  | @attach us fs e prev _ old fresh ih =>
    rw [List.countP_cons,List.countP_cons]
    have edge : ∀ a ∈ fs, a.u ∈ us := by
      clear ih old fresh
      induction prev with
      | start => simp
      | attach _ _ atU _ ip =>
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · exact List.mem_cons_of_mem _ atU
        · exact List.mem_cons_of_mem _ (ip a ha)
    by_cases h : 0 < us.countP S
    · have := ih h
      cases hu : S e.u <;> cases hv : S e.v <;> simp [internal,hu,hv] <;> omega
    · have no : ∀ a ∈ us, ¬ S a = true :=
        List.countP_eq_zero.mp (Nat.eq_zero_of_not_pos h)
      have zero : fs.countP (internal S) = 0 := List.countP_eq_zero.mpr (by
        intro a ha
        simp [internal,no _ (edge a ha)])
      rw [zero]
      simp only [internal]
      have := no _ old
      simp [this]

theorem recorded_bound (i : Input) : (run i).recorded.length + 1 ≤ i.G.n := by
  have iter (n : Nat) (s : State) (ok : Invariant i s) :
      (iterate i n s).recorded.length + 1 ≤ (labels i s).length + s.recorded.length := by
    induction n generalizing s with
    | zero =>
      have member : s.color i.root ∈ labels i s := List.mem_filter.mpr
        ⟨List.mem_range.mpr (ok.inRange _ i.validRoot),decide_eq_true (ok.stable _)⟩
      have := List.length_pos_of_mem member
      rw [iterate]; omega
    | succ n ih =>
      rw [iterate]
      cases ev : next i s with
      | none =>
        have member : s.color i.root ∈ labels i s := List.mem_filter.mpr
          ⟨List.mem_range.mpr (ok.inRange _ i.validRoot),decide_eq_true (ok.stable _)⟩
        have := List.length_pos_of_mem member
        change s.recorded.length + 1 ≤ _
        omega
      | some b => exact Nat.le_trans (ih _ (ok.stepInv ev)) (progress ok ev).2
  have le : (labels i initial).length ≤ i.G.n := by
    unfold labels Input.vertices
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  exact Nat.le_trans (iter _ _ (inv_start i)) le

theorem records_inside (i : Input) : (run i).recorded ⊆ i.G.oriented := by
  intro e he
  exact List.mem_append_left _ ((run_spec i).1.tight e he).1

theorem records_span (conn : Connected i.G) :
    Metric.Spans [i.root] (run i).recorded i.vertices := by
  intro S root closed v hv
  exact (records_connect conn S closed v (List.mem_range.mp hv)).trans
    (root _ List.mem_cons_self)

def spanning (i : Input) := Metric.extract i.G.n i.root (run i).recorded

theorem spanning_spec (conn : Connected i.G) :
    Feasible i.G i.G.n (spanning i) ∧
    Metric.Preserves (run i).recorded (spanning i).edges ∧
    (run i).recorded.length + 1 = i.G.n := by
  have pos : 0 < i.G.n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.validRoot
  obtain ⟨ft,rest,perm⟩ := Metric.extract_spec pos i.validRoot (records_inside i)
    (records_span conn) List.nodup_range (by simp [Input.vertices])
  have len := (perm Rat Edge.weight (fun _ => rfl)).length_eq
  simp only [List.length_map,List.length_append] at len
  have := recorded_bound i
  have := ft.tree.count
  have := ft.quota
  have nil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [nil,List.append_nil] at perm
  exact ⟨ft,perm,by omega⟩

theorem records_sparse (conn : Connected i.G) :
    Sparse i.vertices (run i).recorded := by
  obtain ⟨ft,perm,_⟩ := spanning_spec conn
  have verts : (spanning i).vertices.Perm i.vertices := by
    apply List.perm_iff_count.mpr
    intro v
    have nd : i.vertices.Nodup := List.nodup_range
    have eq : v ∈ (spanning i).vertices ↔ v ∈ i.vertices :=
      ⟨fun h => List.mem_range.mpr (ft.tree.valid _ h),fun h => ft.spans (List.mem_range.mp h)⟩
    simp only [ft.tree.distinct.count,nd.count,eq]
  intro S pos
  rw [← verts.countP_eq S] at pos ⊢
  have bound := sparse_builds ft.tree S pos
  have pf := perm Bool (internal S) (fun e => Bool.and_comm _ _)
  have eq := pf.countP_eq id
  simp only [List.countP_map,Function.id_comp] at eq
  rw [eq]; exact bound

end KMST.Growth
