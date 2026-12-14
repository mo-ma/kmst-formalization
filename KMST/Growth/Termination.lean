import KMST.Growth.Run

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Growth
section
variable [funding : Funding]

variable {i : Input} {s : State}

def rootSide (i : Input) (s : State) (v : Nat) := s.color v == s.color i.root

theorem stopped_edge (done : next i s = none) {e : Edge} (he : e ∈ i.G.edges) :
    rootSide i s e.u = rootSide i s e.v := by
  apply Classical.byContradiction
  intro diff
  have sep : s.color e.u ≠ s.color e.v := by
    intro same
    exact diff (by simp [rootSide,same])
  have active : site s i.root ∈ batch i s :=
    List.mem_map.mpr ⟨i.root,root_leads i s,rfl⟩
  have load : 0 < rate (batch i s) (crosses e) :=
    rate_pos active (decide_eq_true diff)
  have someTime : ∃ a, alarm i s.trace (batch i s) (.edge e) = some a := by
    simp [alarm,Resource.meter,load]
    split <;> exact ⟨_,rfl⟩
  obtain ⟨a,ha⟩ := someTime
  have mem : a ∈ schedule i s := List.mem_filterMap.mpr ⟨_,pending_edge he sep,ha⟩
  have eq : schedule i s = [] := earliest_none done
  rw [eq] at mem
  contradiction

theorem joined (conn : Connected i.G) (done : next i s = none) :
    ∀ v < i.G.n, s.color v = s.color i.root := by
  obtain ⟨t,ht⟩ := conn
  have same : ∀ e ∈ t.edges, rootSide i s e.u = rootSide i s e.v := by
    intro e he
    rcases List.mem_append.mp (ht.tree.in_graph he) with hi | hi
    · exact stopped_edge done hi
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hi
      exact (stopped_edge done hf).symm
  intro v hv
  have eq := ht.tree.same_side same v (ht.spans hv) _ (ht.spans i.validRoot)
  simpa [rootSide] using eq

theorem records_connect (conn : Connected i.G) (P : Nat → Bool)
    (closed : ∀ e ∈ (run i).recorded, P e.u = P e.v)
    (v : Nat) (hv : v < i.G.n) : P v = P i.root := by
  obtain ⟨ok,done,_⟩ := run_spec i
  exact ok.closure P closed _ _ (joined conn done v hv)

end

variable {i : Input} {s : State} {v : Nat}

theorem run_lower {k : Nat} {t : Tree} (ft : Feasible i.G k t)
    (fixed : i.fixed ⊆ t.vertices) :
    lower i (run i).trace k ≤ mass (run i).trace (assigned i t.vertices) ∧
    mass (run i).trace (assigned i t.vertices) ≤ mass (run i).trace (meets i t.vertices) ∧
    mass (run i).trace (meets i t.vertices) ≤ t.cost :=
  (run_spec i).1.dual.lower_bound ft fixed

theorem run_counts (i : Input) (c : Connected i.G) (k : Nat) :
    (run i).phases.length ≤ 2 * bits (i.G.encode k) ∧
    (run i).trace.length ≤ 2 * bits (i.G.encode k) ^ 2 := by
  obtain ⟨ok,_,time⟩ := run_spec i
  have hn := vertices_le_bits c k
  have ht := Nat.le_trans time (Nat.mul_le_mul_left 2 hn)
  refine ⟨ht,Nat.le_trans ok.size ?_⟩
  rw [Nat.pow_two, ← Nat.mul_assoc]
  exact Nat.mul_le_mul ht hn

end KMST.Growth
