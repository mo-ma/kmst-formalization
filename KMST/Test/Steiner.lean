import KMST.Test.Compress

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth

def candidates (G : Graph) (r : Nat) (us : List Nat) :=
  ((pathChoices G us.length).map (fun ps => connect r ps.flatten)).filter
    (fun t => decide (us ⊆ t.vertices))

def steiner (G : Graph) (r : Nat) (us : List Nat) :=
  (least Tree.cost (candidates G r us)).getD ⟨[r],[]⟩

def Joins (G : Graph) (us : List Nat) (t : Tree) :=
  Builds G t.vertices t.edges ∧ us ⊆ t.vertices

structure Minimum (G : Graph) (us : List Nat) (t : Tree) : Prop where
  feasible : Joins G us t
  optimal : ∀ u, Joins G us u → t.cost ≤ u.cost

variable {G : Graph} {us : List Nat} {r : Nat} {t : Tree} {ps : List (List Edge)}

theorem paths_in (conn : Connected G) {m : Nat} (h : ps ∈ pathChoices G m) :
    ps.flatten ⊆ G.oriented := by
  intro e he
  obtain ⟨es,hes,he⟩ := List.mem_flatten.mp he
  exact paths_valid conn ((words_iff.mp h).1 hes) he

theorem candidate_valid (conn : Connected G) (hr : r < G.n) (h : t ∈ candidates G r us) :
    Joins G us t := by
  obtain ⟨mem,sub⟩ := List.mem_filter.mp h
  obtain ⟨ps,hp,rfl⟩ := List.mem_map.mp mem
  exact ⟨(connect_spec (us := []) hr (paths_in conn hp)
    (by intro _ _ _ _ hx;contradiction)).1,of_decide_eq_true sub⟩

theorem candidate_bound (conn : Connected G) (hr : r ∈ us) (h : Joins G us t) :
    ∃ u ∈ candidates G r us, u.cost ≤ t.cost := by
  obtain ⟨ps,hp,span,bound⟩ := compress conn h.1 hr h.2
  obtain ⟨_,incl,le⟩ := connect_spec (h.1.valid _ (h.2 hr)) (paths_in conn hp) span
  exact ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨ps,hp,rfl⟩,decide_eq_true incl⟩,Rat.le_trans le bound⟩

theorem steiner_spec (conn : Connected G) (hr : r ∈ us) (valid : us ⊆ List.range G.n) :
    Minimum G us (steiner G r us) := by
  obtain ⟨t,ft⟩ := conn
  have joined : Joins G us t := ⟨ft.tree,fun _ h => ft.spans (List.mem_range.mp (valid h))⟩
  have connected : Connected G := ⟨_,ft⟩
  obtain ⟨u,hu,_⟩ := candidate_bound connected hr joined
  obtain ⟨v,eq,_⟩ := has_least Tree.cost hu
  obtain ⟨hv,best⟩ := least_some eq
  rw [steiner,eq,Option.getD_some]
  refine ⟨candidate_valid connected (List.mem_range.mp (valid hr)) hv,?_⟩
  intro z hz
  obtain ⟨y,hy,le⟩ := candidate_bound connected hr hz
  exact Rat.le_trans (best _ hy) le

theorem steiner_compare (conn : Connected G) (hr : r ∈ us) (valid : us ⊆ List.range G.n)
    {es : List Edge} (sub : es ⊆ G.oriented) (span : Metric.Spans [r] es us) :
    (steiner G r us).cost ≤ total Edge.weight es := by
  obtain ⟨tree,cover,price⟩ := connect_spec (List.mem_range.mp (valid hr)) sub span
  exact Rat.le_trans ((steiner_spec conn hr valid).optimal _ ⟨tree,cover⟩) price

theorem candidates_size (G : Graph) (r : Nat) (us : List Nat) :
    (candidates G r us).length ≤ (G.n*G.n+1)^(2*us.length) := by
  unfold candidates
  refine Nat.le_trans (List.length_filter_le _ _) ?_
  rw [List.length_map]
  exact pathChoices_size G us.length

end KMST.Test
