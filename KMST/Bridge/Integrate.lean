import KMST.Bridge.Links

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Build actual interpolation slices from a limiting execution. The
inactive count uses connected components of the whole induced inactive
forest. Its degree deficit is unchanged by adjacent contractions. -/
namespace KMST.Bridge
open Growth Closure

def components (t : Tree) (P : Mask) : Rat :=
  (t.vertices.countP P : Rat) - (t.edges.countP (internal P) : Rat)

theorem components_eq (t : Tree) (P : Mask) :
    (degree P t.edges : Rat) = imbalanceAt t P + 2 * components t P := by
  have eq := congrArg (fun n : Nat => (n : Rat)) (endpoint_count P t.edges)
  simp only [Rat.natCast_add,Rat.natCast_mul] at eq
  unfold imbalanceAt components
  grind

variable {i j : Input} {D : List Site} {s : State} {t : Tree} {r v : Nat}
  {e f : Edge} {d tol : Rat} {T : Trace}

def Layer.slice (l : Layer i j D s) (fr : Frame i D t r v) (link : Link i v f)
    (nn : 0 ≤ d) : Slice where
  dt := d
  a := rate (batch j s) (meets i t.vertices)
  b := components t (idle j s)
  activeDegree := degreeRate (batch j s) t.edges
  inactiveDegree := degree (idle j s) t.edges
  temporary := bit (idle j s r)
  exceptional := bit (idle j s v)
  exposed := rate (batch j s) (leak i t)
  linkRate := rate (batch j s) (crosses f)
  nonneg := nn
  tree := by
    rw [components_eq]
    have := l.identity fr;grind
  leaves := by
    rw [components_eq]
    have := l.idle_bound fr
    unfold score at this;grind
  link := l.double fr link

theorem integrate (ls : Layers i j D T) (fr : Frame i D t r v)
    (first : Link i r e) (last : Link i v f) :
    ∃ events : List Slice,
      total Slice.cost events = fullLoad T t.edges ∧
      total Slice.corrected events = mass T (assigned i t.vertices) ∧
      total Slice.firstError events ≤ mass T (crosses e) ∧
      total Slice.secondError events = mass T (crosses f) := by
  induction ls with
  | nil =>
    refine ⟨[],?_⟩
    rw [fullLoad,load_nil]
    exact ⟨rfl,rfl,Rat.le_refl,rfl⟩
  | @add T s d _ nn ok ih =>
    obtain ⟨ss,cost,corrected,a,b⟩ := ih
    simp only [fullLoad_extend,mass_extend]
    by_cases zero : d = 0
    · refine ⟨ss,?_⟩;simp only [zero,Rat.zero_mul,Rat.add_zero,cost,corrected,b,true_and]
      exact ⟨a,trivial⟩
    have l := ok (by grind)
    refine ⟨l.slice fr last nn :: ss,?_⟩
    simp only [total,cost,corrected,b]
    have price : Slice.cost (l.slice fr last nn) = d * degreeRate (batch j s) t.edges := rfl
    have corr : Slice.corrected (l.slice fr last nn) =
        d * rate (batch j s) (assigned i t.vertices) := by
      change d * (rate _ (meets i t.vertices) - rate _ (leak i t)) = _
      rw [leak_split];grind
    have temp : Slice.firstError (l.slice fr last nn) ≤ d * rate (batch j s) (crosses e) :=
      Rat.mul_le_mul_of_nonneg_left (l.link first) nn
    have extra : Slice.secondError (l.slice fr last nn) = d * rate (batch j s) (crosses f) := rfl
    grind

theorem assigned_exclusion {xs ys : List Nat} (pos : Nonneg T) (nd : ys.Nodup)
    (dis : ∀ a ∈ xs, a ∉ ys) :
    mass T (assigned i xs) + total (fun w => mass T (owner i w)) ys ≤ mass T (nonroot i) := by
  induction T with
  | nil =>
    have empty : total (fun w => mass [] (owner i w)) ys = 0 := total_zero (fun _ _ => rfl)
    rw [empty,Rat.add_zero];exact Rat.le_refl
  | cons pair T ih =>
    obtain ⟨c,d⟩ := pair
    obtain ⟨nn,tail⟩ := List.forall_mem_cons.mp pos
    change 0 ≤ d at nn
    have := ih tail
    simp only [mass_cons,total_add,paid_once i c d ys nd]
    by_cases h : c.owner ∈ xs
    · have no := dis _ h
      simp only [assigned] at *
      simp only [h,no,decide_true,decide_false,Bool.and_true,Bool.and_false,
        Bool.false_eq_true,if_false]
      grind
    · simp only [assigned] at *
      by_cases eq : nonroot i c = true <;> simp [h,eq] <;> grind

theorem Frame.funds (fr : Frame i D t r v) :
    mass (run i).trace (assigned i t.vertices) ≤ lower i (run i).trace t.vertices.length := by
  let ys := i.vertices.filter (fun w => decide (w ∉ t.vertices))
  have nd : ys.Nodup := List.Nodup.sublist List.filter_sublist List.nodup_range
  have sub : t.vertices ⊆ i.vertices := fun _ h => List.mem_range.mpr (fr.tree.valid _ h)
  have out : ∀ a ∈ t.vertices, a ∉ ys :=
    fun _ h mem => (of_decide_eq_true (List.mem_filter.mp mem).2) h
  have both : (t.vertices ++ ys).Nodup := List.nodup_append.mpr
    ⟨fr.tree.distinct,nd,fun a ha b hb eq => out b (eq ▸ ha) hb⟩
  have len : ys.length = i.G.n - t.vertices.length := by
    have all : i.vertices ⊆ t.vertices ++ ys := by
      intro a ha
      by_cases yes : a ∈ t.vertices
      · exact List.mem_append_left _ yes
      · exact List.mem_append_right _ (List.mem_filter.mpr ⟨ha,decide_eq_true yes⟩)
    have back : t.vertices ++ ys ⊆ i.vertices :=
      List.append_subset.mpr ⟨sub,List.filter_sublist.subset⟩
    have le := length_subset both back
    have ge := length_subset List.nodup_range all
    simp only [List.length_append,Input.vertices,List.length_range] at le ge
    omega
  have allPaid : total (fun w => mass (run i).trace (owner i w)) ys =
      i.price * (ys.length : Rat) := by
    rw [total_congr (g := fun _ => i.price) (fun w hw =>
      fr.omitted _ (List.mem_filter.mp hw).1 (of_decide_eq_true (List.mem_filter.mp hw).2))]
    change total (fun _ => i.price) ys = _
    clear nd out both len
    clear_value ys
    induction ys with
    | nil => simp [total,Rat.mul_zero]
    | cons x xs ih => rw [total,ih,List.length_cons,Rat.natCast_add];grind
  have bound := assigned_exclusion (i := i) (run_spec i).1.dual.positive nd out
  rw [allPaid,len] at bound
  unfold lower;grind

theorem interpolate (ls : Layers i j D T) (eq : Flow.Equal T (run i).trace)
    (fr : Frame i D t r v) (short : Short i tol) :
    SizeCost (lower i (run i).trace t.vertices.length) tol t.cost := by
  obtain ⟨e,he,er,ea,le⟩ := short r (fr.tree.valid _ fr.first)
  obtain ⟨f,hf,fv,fa,lf⟩ := short v (fr.tree.valid _ fr.last)
  obtain ⟨ss,cost,corr,a,b⟩ := integrate ls fr (e := e) (f := f) ⟨he,er,ea⟩ ⟨hf,fv,fa⟩
  have tight : ∀ e ∈ t.edges, mass T (crosses e) = e.weight :=
    fun e h => (eq _).trans (fr.tight e h)
  rw [fullLoad_eq tight] at cost
  rw [eq _] at corr a b
  have load := (run_spec i).1.dual.loads
  refine .transition ⟨ss,?_,?_,?_,?_⟩
  · rw [cost];exact Rat.le_refl
  · rw [corr];exact fr.funds
  · exact Rat.le_trans a (Rat.le_trans (load _ (List.mem_append_left _ he)) le)
  · rw [b];exact Rat.le_trans (load _ (List.mem_append_left _ hf)) lf

end KMST.Bridge
