import KMST.IntegerCosts.Bottleneck

/-! One rounding on the input graph, before metric completion. The cost cap
is twice the upper bound on the rounded optimum. -/
namespace KMST.IntegerCosts
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [knobs : Tuning]

/-- The least dyadic scale with resolution ≤ 6 M, where resolution * η = 1.
The admissibility inequalities imply resolution > 6. -/
def exponent : Nat := ((resolution-1)/6).log2 + 1
def M : Nat := 2^exponent

theorem M_pos : 0 < M := Nat.pow_pos (by decide)

theorem M_bound : resolution ≤ 6*M := by
  have h : (resolution-1)/6 < M := Nat.lt_log2_self
  omega

theorem rounding_budget : 1/(M : Rat) ≤ 6*explicit.eta := by
  have p := Rat.natCast_pos.mpr M_pos
  have le := Rat.natCast_le_natCast.mpr M_bound
  rw [Rat.natCast_mul,Rat.natCast_ofNat] at le
  have h := Rat.mul_le_mul_of_nonneg_right le (Rat.le_of_lt parameters_valid.etaLo)
  rw [resolution_eta] at h
  apply Rat.le_of_mul_le_mul_right _ p
  rw [Rat.div_mul_cancel (by grind)]
  grind

theorem numerical_scale : @M numerical = 2^24 := by decide +kernel

def lower (s : Nat) := M*s
def upper (s : Nat) := lower s*s
def limit (s : Nat) := 2*upper s
def unit (s : Nat) (q : Rat) := q / (lower s : Rat)
def floorN (x : Rat) := x.num.toNat / x.den
def label (s : Nat) (q : Rat) (e : Edge) :=
  min (floorN (e.weight / unit s q)) (limit s)

def convert (s : Nat) (q : Rat) (e : Edge) : Edge :=
  ⟨e.u,e.v,label s q e,Rat.natCast_nonneg⟩

def rounded (G : Graph) (s : Nat) (q : Rat) : Graph :=
  ⟨G.n,G.edges.map (convert s q),by
    intro e h
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
    exact G.endpoints f hf⟩

def project (s : Nat) (q : Rat) (t : Tree) : Tree :=
  ⟨t.vertices,t.edges.map (convert s q)⟩

/-- Match the endpoints and the rounded cost. Parallel edges are allowed. -/
def recover (G : Graph) (s : Nat) (q : Rat) (e : Edge) :=
  (G.oriented.find? (fun f => decide (convert s q f = e))).getD e

def restore (G : Graph) (s : Nat) (q : Rat) (t : Tree) : Tree :=
  ⟨t.vertices,t.edges.map (recover G s q)⟩

variable {G : Graph} {k s : Nat} {q : Rat} {t : Tree}

theorem oriented (G : Graph) (s : Nat) (q : Rat) :
    (rounded G s q).oriented = G.oriented.map (convert s q) := by
  simp only [Graph.oriented,rounded,List.map_append,List.map_map]
  rfl

theorem integral (G : Graph) (s : Nat) (q : Rat) :
    ∀ e ∈ (rounded G s q).oriented, ∃ n ≤ limit s, e.weight = (n : Rat) := by
  rw [oriented]
  intro e h
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp h
  exact ⟨_,Nat.min_le_right _ _,rfl⟩

theorem feasible_project (s : Nat) (q : Rat) (ht : Feasible G k t) :
    Feasible (rounded G s q) k (project s q t) := by
  have aux {vs es} (h : Builds G vs es) : Builds (rounded G s q) vs (es.map (convert s q)) := by
    induction h with
    | start hv => exact .start hv
    | @attach _ _ e _ he old fresh ih =>
      exact .attach (e := convert s q e) ih (by rw [oriented];exact List.mem_map.mpr ⟨_,he,rfl⟩) old fresh
  exact ⟨aux ht.tree,ht.quota⟩

theorem connected (s : Nat) (q : Rat) (c : Connected G) : Connected (rounded G s q) := by
  obtain ⟨t,h⟩ := c
  exact ⟨_,feasible_project s q h⟩

private theorem recover_spec {e : Edge} (he : e ∈ (rounded G s q).oriented) :
    recover G s q e ∈ G.oriented ∧ convert s q (recover G s q e) = e := by
  rw [oriented] at he
  obtain ⟨f,hf,eq⟩ := List.mem_map.mp he
  unfold recover
  cases h : G.oriented.find? (fun b => decide (convert s q b = e)) with
  | none => exact False.elim (List.find?_eq_none.mp h f hf (decide_eq_true eq))
  | some x =>
    have ok := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h,of_decide_eq_true ok⟩

theorem restored (ht : Feasible (rounded G s q) k t) :
    Feasible G k (restore G s q t) ∧ project s q (restore G s q t) = t := by
  have aux {vs es} (b : Builds (rounded G s q) vs es) :
      Builds G vs (es.map (recover G s q)) ∧
      (es.map (recover G s q)).map (convert s q) = es := by
    induction b with
    | start hv => exact ⟨.start hv,rfl⟩
    | @attach vs es e _ he old fresh ih =>
      obtain ⟨inside,eq⟩ := recover_spec he
      have u : (recover G s q e).u = e.u := by have := congrArg Edge.u eq;exact this
      have v : (recover G s q e).v = e.v := by have := congrArg Edge.v eq;exact this
      simp only [List.map_cons,eq,ih.2]
      exact ⟨by rw [← v]; exact .attach ih.1 inside (by rwa [u]) (by rwa [v]),True.intro⟩
  exact ⟨⟨(aux ht.tree).1,ht.quota⟩,by
    simp only [project,restore,(aux ht.tree).2]⟩

theorem floor_bounds {x : Rat} (hx : 0 ≤ x) :
    (floorN x : Rat) ≤ x ∧ x < (floorN x : Rat)+1 := by
  have eq : ((floorN x : Nat) : Int) = x.floor := by
    rw [floorN,Int.natCast_ediv,Int.toNat_of_nonneg (Rat.num_nonneg.mpr hx),Rat.floor_def]
  have hi := Rat.lt_floor_add_one x
  rw [Rat.intCast_add,Rat.intCast_one] at hi
  rw [← Rat.intCast_natCast,eq]
  exact ⟨Rat.floor_le _,hi⟩

theorem unit_spec (hs : 0 < s) (hq : 0 < q) :
    0 < unit s q ∧ (lower s : Rat)*unit s q = q ∧
    (s : Rat)*unit s q = q/(M : Rat) := by
  have mp : 0 < (M : Rat) := Rat.natCast_pos.mpr M_pos
  have lo : 0 < (lower s : Rat) := Rat.natCast_pos.mpr (Nat.mul_pos M_pos hs)
  have eq : (lower s : Rat)*unit s q = q := by
    rw [Rat.mul_comm,unit,Rat.div_mul_cancel (by grind)]
  have pos : 0 < unit s q := Rat.lt_of_mul_lt_mul_left (by rw [Rat.mul_zero,eq];exact hq)
    (Rat.le_of_lt lo)
  refine ⟨pos,eq,?_⟩
  rw [lower,Rat.natCast_mul] at eq
  rw [Rat.mul_assoc,Rat.mul_comm (M:Rat)] at eq
  exact (Rat.mul_div_cancel (a := (s:Rat) * unit s q) (b := (M:Rat)) (by grind)).symm.trans
    (congrArg (· / (M:Rat)) eq)

theorem rounded_down (h : 0 < unit s q) (e : Edge) :
    (convert s q e).weight * unit s q ≤ e.weight ∧
    ((convert s q e).weight < (limit s : Rat) →
      e.weight < ((convert s q e).weight + 1) * unit s q) := by
  have eq : e.weight / unit s q * unit s q = e.weight :=
    Rat.div_mul_cancel (by grind)
  have nn : 0 ≤ e.weight / unit s q := Rat.le_of_mul_le_mul_right
    (by rw [Rat.zero_mul,eq];exact e.nonneg) h
  obtain ⟨le,lt⟩ := floor_bounds nn
  constructor
  · have cmp : (convert s q e).weight ≤ (floorN (e.weight / unit s q) : Rat) :=
      Rat.natCast_le_natCast.mpr (Nat.min_le_left _ _)
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.le_trans cmp le)
      (Rat.le_of_lt h)) (by rw [eq];exact Rat.le_refl)
  · intro small
    have lt' : label s q e < limit s := Rat.natCast_lt_natCast.mp small
    change e.weight < ((label s q e : Rat)+1)*_
    unfold label at *
    rw [Nat.min_eq_left (by omega)]
    exact (Rat.div_lt_iff h).mp lt

theorem projection (h : 0 < unit s q) (t : Tree) :
    (project s q t).cost * unit s q ≤ t.cost ∧
    ((project s q t).cost < (limit s : Rat) →
      t.cost ≤ (project s q t).cost * unit s q + (t.edges.length : Rat)*unit s q) := by
  simp only [project,Tree.cost]
  induction t.edges with
  | nil => simp [total];grind
  | cons e es ih =>
    obtain ⟨a,b⟩ := rounded_down h e
    have := e.nonneg
    have := (convert s q e).nonneg
    have nn : 0 ≤ total Edge.weight (es.map (convert s q)) := Tree.nonneg ⟨[],_⟩
    rw [List.map_cons,total,total,List.length_cons,Rat.natCast_add]
    constructor
    · have := ih.1;grind
    · intro small
      have := b (by grind)
      have := ih.2 (by grind)
      grind

end KMST.IntegerCosts
