import KMST.Metric.Restore
import KMST.Metric.Paths

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A complete graph on a selected list of vertices. Local numbers are
positions in R. All distances are computed in the original graph, so
shortest paths may visit discarded vertices. -/
namespace KMST.Metric

def code (R : List Nat) (v : Nat) := R.idxOf v
def decode (R : List Nat) (x : Nat) := R.getD x 0

structure Region (G : Graph) (R : List Nat) : Prop where
  distinct : R.Nodup
  valid : ∀ v ∈ R, v < G.n

variable {G : Graph} {R vs : List Nat} {es : List Edge} {u v x y k : Nat} {t : Tree}

theorem decode_mem (hx : x < R.length) : decode R x ∈ R := by
  rw [decode,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hx]
  exact List.getElem_mem hx

theorem decode_code (h : v ∈ R) : decode R (code R v) = v := by
  unfold decode code
  induction R with
  | nil => contradiction
  | cons u R ih =>
    by_cases eq : u = v
    · subst u; simp
    · have hm := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      have neq : (u == v) = false := by simp [eq]
      simp only [List.idxOf_cons,neq,cond_false,List.getD_cons_succ,ih hm]

theorem code_decode (nd : R.Nodup) (h : x < R.length) : code R (decode R x) = x := by
  induction R generalizing x with
  | nil => simp at h
  | cons u R ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    cases x with
    | zero => simp [decode,code]
    | succ x =>
      have hx : x < R.length := by simpa using h
      have ne : u ≠ decode R x := fun eq => fresh (eq.symm ▸ decode_mem hx)
      change (u :: R).idxOf (decode R x) = x+1
      rw [List.idxOf_cons]
      have neq : (u == decode R x) = false := by simp [ne]
      simp only [neq,cond_false,show R.idxOf (decode R x) = x from ih tail hx]

theorem nodup_map_inverse {xs : List Nat} {f g : Nat → Nat}
    (nd : xs.Nodup) (inv : ∀ a ∈ xs, g (f a) = a) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨ha,ht⟩ := List.forall_mem_cons.mp inv
    refine List.nodup_cons.mpr ⟨?_,ih tail ht⟩
    intro bad
    obtain ⟨b,hb,eq⟩ := List.mem_map.mp bad
    have ba := ((ht _ hb).symm.trans (congrArg g eq)).trans ha
    exact fresh (ba ▸ hb)

def link (G : Graph) (R : List Nat) (x y : Nat) : Edge :=
  ⟨x,y,distance G (decode R x) (decode R y),nonneg _ _ _⟩

def closure (G : Graph) (R : List Nat) : Graph where
  n := R.length
  edges := (List.range R.length).flatMap (fun x => (List.range R.length).map (link G R x))
  endpoints := by
    intro e he
    obtain ⟨x,hx,hm⟩ := List.mem_flatMap.mp he
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
    exact ⟨List.mem_range.mp hx,List.mem_range.mp hy⟩

theorem link_mem (G : Graph) (hx : x < R.length) (hy : y < R.length) :
    link G R x y ∈ (closure G R).edges :=
  List.mem_flatMap.mpr ⟨x,List.mem_range.mpr hx,List.mem_map.mpr ⟨y,List.mem_range.mpr hy,rfl⟩⟩

theorem closure_count (G : Graph) (R : List Nat) :
    (closure G R).edges.length = R.length ^ 2 := by
  have size (xs : List Nat) :
      (xs.flatMap (fun x => (List.range R.length).map (link G R x))).length =
        xs.length * R.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  exact (size (List.range R.length)).trans (by rw [List.length_range,Nat.pow_two])

theorem closure_connected (G : Graph) (pos : 0 < R.length) : Connected (closure G R) := by
  let H := closure G R
  have cover : Spans [0] H.edges (List.range R.length) := by
    intro S start closed x hx
    exact (closed _ (link_mem G pos (List.mem_range.mp hx))).symm.trans
      (start 0 List.mem_cons_self)
  have sub : H.edges ⊆ H.oriented := fun _ h => List.mem_append_left _ h
  exact ⟨_,(extract_spec pos (show 0 < H.n from pos) sub cover List.nodup_range
    (by simp)).1⟩

theorem Region.bound (reg : Region G R) (hx : x < R.length) : decode R x < G.n :=
  reg.valid _ (decode_mem hx)

theorem weight_eq (conn : Connected G) (reg : Region G R) {e : Edge}
    (he : e ∈ (closure G R).oriented) :
    e.weight = distance G (decode R e.u) (decode R e.v) := by
  have direct {a : Edge} (ha : a ∈ (closure G R).edges) :
      a.weight = distance G (decode R a.u) (decode R a.v) := by
    obtain ⟨x,_,hm⟩ := List.mem_flatMap.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hm
    rfl
  rcases List.mem_append.mp he with h | h
  · exact direct h
  · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    obtain ⟨hx,hy⟩ := (closure G R).endpoints _ ha
    exact (direct ha).trans (symmetry conn (reg.bound hx) (reg.bound hy))

def liftEdge (G : Graph) (R : List Nat) (e : Edge) := link G R (code R e.u) (code R e.v)

def liftTree (G : Graph) (R : List Nat) (t : Tree) : Tree :=
  ⟨t.vertices.map (code R),t.edges.map (liftEdge G R)⟩

theorem lift_builds (conn : Connected G) (b : Builds G vs es) (sub : vs ⊆ R) :
    Builds (closure G R) (vs.map (code R)) (es.map (liftEdge G R)) ∧
    total Edge.weight (es.map (liftEdge G R)) ≤ total Edge.weight es := by
  induction b with
  | start => exact ⟨.start (List.idxOf_lt_length_of_mem (sub List.mem_cons_self)),Rat.le_refl⟩
  | @attach ws fs e _ he old fresh ih =>
    have tail : ws ⊆ R := fun _ h => sub (List.mem_cons_of_mem _ h)
    obtain ⟨prev,le⟩ := ih tail
    have hu := tail old
    have hv : e.v ∈ R := sub List.mem_cons_self
    have newV : code R e.v ∉ ws.map (code R) := by
      intro h
      obtain ⟨w,hw,eq⟩ := List.mem_map.mp h
      have ev := ((decode_code (tail hw)).symm.trans (congrArg (decode R) eq)).trans
        (decode_code hv)
      exact fresh (ev ▸ hw)
    have hin := link_mem G (List.idxOf_lt_length_of_mem hu) (List.idxOf_lt_length_of_mem hv)
    refine ⟨.attach prev (List.mem_append_left _ hin) (List.mem_map_of_mem old) newV,?_⟩
    obtain ⟨xu,xv⟩ := Graph.oriented_bounds he
    have cost := (shortest conn xu xv).2.2 _ (Walk.one he)
    simp only [List.map_cons,total,liftEdge,link,decode_code hu,decode_code hv] at *
    grind

theorem lift_feasible (conn : Connected G) (ft : Feasible G k t) (sub : t.vertices ⊆ R) :
    Feasible (closure G R) k (liftTree G R t) ∧ (liftTree G R t).cost ≤ t.cost := by
  obtain ⟨b,c⟩ := lift_builds conn ft.tree sub
  exact ⟨⟨b,by simp [liftTree,ft.quota]⟩,c⟩

end KMST.Metric
