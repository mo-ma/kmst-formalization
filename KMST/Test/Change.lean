import KMST.Test.Size

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Keep the old edges and add one optimized route per ordered pair.
All later distance calls use the shortest-path table on the resulting graph. -/
namespace KMST.Test
open Growth

def quote (q : Scale) (G : Graph) (x y : Nat) :=
  fee q + fare q G y (bestRoute q G x y) x

def link (q : Scale) (G : Graph) (x y : Nat) : Edge :=
  ⟨x,y,if 0 ≤ quote q G x y then quote q G x y else 0,by split;assumption;exact Rat.le_refl⟩

def change (q : Scale) (G : Graph) : Graph where
  n := G.n
  edges := G.edges ++ (List.range G.n).flatMap fun x => (List.range G.n).map (link q G x)
  endpoints := by
    intro e he
    rcases List.mem_append.mp he with old|added
    · exact G.endpoints _ old
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp added
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    exact ⟨List.mem_range.mp hx,List.mem_range.mp hy⟩

variable {q : Scale} {G : Graph} {a : Block} {x y : Nat} {bs : Chain} {e : Edge}

theorem link_mem (q : Scale) (hx : x < G.n) (hy : y < G.n) :
    link q G x y ∈ (change q G).oriented :=
  List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨x,List.mem_range.mpr hx,List.mem_map.mpr ⟨y,List.mem_range.mpr hy,rfl⟩⟩))

theorem kept (q : Scale) (G : Graph) : G.oriented ⊆ (change q G).oriented := by
  intro e he
  rcases List.mem_append.mp he with old|rev
  · exact List.mem_append_left _ (List.mem_append_left _ old)
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp rev
  exact Graph.flip_mem (List.mem_append_left _ (List.mem_append_left _ hf))

theorem change_conn (q : Scale) (conn : Connected G) : Connected (change q G) := by
  obtain ⟨t,b,sz⟩ := conn
  have lift {vs es} (h : Builds G vs es) : Builds (change q G) vs es := by
    induction h with
    | start ok => exact .start ok
    | attach _ he old fresh ih => exact .attach ih (kept _ _ he) old fresh
  exact ⟨t,lift b,sz⟩

theorem edge_cases (h : e ∈ (change q G).oriented) :
    e ∈ G.oriented ∨ e = link q G e.u e.v ∨ e = (link q G e.v e.u).flip := by
  rcases List.mem_append.mp h with orig|rev
  · rcases List.mem_append.mp orig with old|added
    · exact .inl (List.mem_append_left _ old)
    obtain ⟨x,_,mem⟩ := List.mem_flatMap.mp added
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
    exact .inr (.inl rfl)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp rev
  rcases List.mem_append.mp ha with old|added
  · exact .inl (Graph.flip_mem (List.mem_append_left _ old))
  obtain ⟨x,_,mem⟩ := List.mem_flatMap.mp added
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
  exact .inr (.inr rfl)

theorem Failed.nonneg (f : Failed q G) (r : Relaxed q G bs) (x y : Nat) :
    0 ≤ fare q G y bs x := by
  induction bs generalizing x with
  | nil => exact Metric.nonneg _ _ _
  | cons a bs ih =>
    have nn := ih r.tail a.dst
    have cost := f.cost (r.valid List.mem_cons_self)
    have travel := Metric.nonneg G x a.src
    have := f.ok.1.2.2.1
    rw [fare];grind

theorem Failed.link_eq (f : Failed q G) (x y : Nat) : (link q G x y).weight = quote q G x y := by
  have nn := f.nonneg (best_spec q G x y).1 x y
  have pos := f.ok.1.pos
  have h : 0 ≤ quote q G x y := by unfold quote fee;grind
  exact if_pos h

theorem relaxed_of_nd (sub : bs ⊆ blocks q G) (nd : (ids bs).Nodup) : Relaxed q G bs := by
  induction bs with
  | nil => trivial
  | cons a bs ih =>
    obtain ⟨ha,tail⟩ := List.cons_subset.mp sub
    rw [ids,List.flatMap_cons] at nd
    obtain ⟨_,later,dis⟩ := List.nodup_append.mp nd
    rw [Relaxed]
    exact ⟨ha,disjoint_fresh (fun v hv hh => dis v hv v hh rfl),ih tail later⟩

theorem ids_valid (sub : bs ⊆ blocks q G) : ids bs ⊆ List.range G.n := by
  intro v hv
  obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hv
  exact (blocks_spec (sub ha)).2.2.1.sub mem

theorem chain_len (f : Failed q G) (sub : bs ⊆ blocks q G) : bs.length ≤ (ids bs).length := by
  induction bs with
  | nil => exact Nat.le_refl _
  | cons a bs ih =>
    obtain ⟨ha,tail⟩ := List.cons_subset.mp sub
    have pos : a.ids ≠ [] := by
      intro none
      have := (blocks_spec ha).2.2.2.1
      rw [none,total] at this
      have := f.ok.1.pos
      grind
    have := List.length_pos_iff.mpr pos
    have := ih tail
    change _ ≤ (a.ids ++ ids bs).length
    rw [List.length_append,List.length_cons];omega

theorem Failed.offer (f : Failed q G) (sub : bs ⊆ blocks q G) (nd : (ids bs).Nodup)
    (x y : Nat) : (link q G x y).weight ≤ fee q + fare q G y bs x := by
  have len := Nat.le_trans (chain_len f sub) (length_subset nd (ids_valid sub))
  rw [List.length_range] at len
  have le := (best_spec q G x y).2.2 _ (relaxed_of_nd sub nd) len
  rw [f.link_eq,quote];grind

end KMST.Test
