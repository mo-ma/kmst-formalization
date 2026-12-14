import KMST.Metric.Closure

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Expand metric trees and compare optima. The executable restore
procedure handles metric answers containing more than k vertices. -/
namespace KMST.Metric

def paths (G : Graph) (R : List Nat) (e : Edge) :=
  path G (decode R e.u) (decode R e.v)

def pool (G : Graph) (R : List Nat) (es : List Edge) := es.flatMap (paths G R)

def restore (G : Graph) (R : List Nat) (k : Nat) (t : Tree) :=
  extract k (decode R (t.vertices.headD 0)) (pool G R t.edges)

variable {G : Graph} {R vs : List Nat} {es : List Edge} {x k m : Nat} {t : Tree}

theorem paths_spec (conn : Connected G) (reg : Region G R) {e : Edge}
    (he : e ∈ (closure G R).oriented) :
    Walk G (decode R e.u) (decode R e.v) (paths G R e) ∧
    (paths G R e).length ≤ G.n-1 ∧ total Edge.weight (paths G R e) = e.weight := by
  obtain ⟨hu,hv⟩ := Graph.oriented_bounds he
  obtain ⟨walk,len,_⟩ := shortest conn (reg.bound hu) (reg.bound hv)
  exact ⟨walk,len,(weight_eq conn reg he).symm⟩

theorem pool_spec (conn : Connected G) (reg : Region G R) (sub : es ⊆ (closure G R).oriented) :
    pool G R es ⊆ G.oriented ∧ (pool G R es).length ≤ es.length * (G.n-1) ∧
    total Edge.weight (pool G R es) = total Edge.weight es := by
  unfold pool
  induction es with
  | nil => exact ⟨by simp,by simp,rfl⟩
  | cons e es ih =>
    obtain ⟨walk,len,cost⟩ := paths_spec conn reg (sub List.mem_cons_self)
    obtain ⟨inc,size,eq⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,
      total_append,total,cost,eq]
    refine ⟨?_,by omega,rfl⟩
    intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact walk.input h
    · exact inc h

theorem pool_spans (conn : Connected G) (reg : Region G R)
    (b : Builds (closure G R) vs es) (hx : x ∈ vs) :
    Spans [decode R x] (pool G R es) (vs.map (decode R)) := by
  intro S start closed v hv
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hv
  have same : ∀ e ∈ es, S (decode R e.u) = S (decode R e.v) := by
    intro e he
    apply (paths_spec conn reg (b.in_graph he)).1.agree S
    intro a ha
    exact closed _ (List.mem_flatMap.mpr ⟨e,he,ha⟩)
  exact (b.same_side (S := fun v => S (decode R v)) same y hy x hx).trans
    (start _ List.mem_cons_self)

theorem restore_spec (conn : Connected G) (reg : Region G R)
    (ft : Feasible (closure G R) m t) (pos : 0 < k) (room : k ≤ m) :
    Feasible G k (restore G R k t) ∧ (restore G R k t).cost ≤ t.cost := by
  have head : t.vertices.headD 0 ∈ t.vertices := by
    have := ft.tree.count
    cases h : t.vertices with
    | nil => simp [h] at this
    | cons => simp
  have nd := nodup_map_inverse (f := decode R) (g := code R) ft.tree.distinct
    (fun v hv => code_decode reg.distinct (ft.tree.valid v hv))
  obtain ⟨sub,_,cost⟩ := pool_spec conn reg ft.tree.in_graph
  have h := extract_bound pos (reg.bound (ft.tree.valid _ head)) sub
    (pool_spans conn reg ft.tree head) nd (by rw [List.length_map,ft.quota];exact room)
  rw [cost] at h
  exact h

theorem lift_optimal (conn : Connected G) (reg : Region G R)
    (opt : Optimal G k t) (sub : t.vertices ⊆ R) :
    Optimal (closure G R) k (liftTree G R t) ∧ (liftTree G R t).cost = t.cost := by
  obtain ⟨ft,le⟩ := lift_feasible conn opt.1 sub
  have pos : 0 < k := by have := opt.1.tree.count; have := opt.1.quota; omega
  have best : ∀ s, Feasible (closure G R) k s → t.cost ≤ s.cost := by
    intro s hs
    obtain ⟨ok,bound⟩ := restore_spec conn reg hs pos (Nat.le_refl _)
    exact Rat.le_trans (opt.2 _ ok) bound
  exact ⟨⟨ft,fun s hs => Rat.le_trans le (best s hs)⟩,Rat.le_antisymm le (best _ ft)⟩

theorem complete_optimal (conn : Connected G) (opt : Optimal G k t) :
    let R := List.range G.n
    Optimal (closure G R) k (liftTree G R t) ∧ (liftTree G R t).cost = t.cost :=
  lift_optimal conn ⟨List.nodup_range,fun _ h => List.mem_range.mp h⟩ opt
    (fun _ h => List.mem_range.mpr (opt.1.tree.valid _ h))

end KMST.Metric
