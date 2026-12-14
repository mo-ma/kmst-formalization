import KMST.Test.Steiner

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Direct search within a single set of labels. The search admits
a root seed or a largest-label seed, as required by the available weight. -/
namespace KMST.Test
open Growth PrizeFlow

structure Scale where
  root : Nat
  h : Labels
  active : Nat → Bool
  upper : Rat
  cap : Nat

def Scale.listed (q : Scale) (G : Graph) (u : Nat) := u < G.n ∧ q.active u = true

def Scale.Valid (q : Scale) (G : Graph) :=
  q.root < G.n ∧ q.h q.root = 0 ∧ 0 < q.upper ∧
    ∀ u, q.listed G u → 0 < q.h u ∧ q.h u ≤ q.upper

structure Labeled (q : Scale) (G : Graph) (us : List Nat) : Prop where
  nd : us.Nodup
  mem : ∀ u ∈ us, q.listed G u

def admissible (q : Scale) (E : PrizeFlow.Set) :=
  E.nodes.Nodup ∧ E.rest ≠ [] ∧ (∀ u ∈ E.rest, q.active u = true) ∧
    (E.seed = q.root ∨ q.active E.seed = true ∧ ∀ u ∈ E.rest, q.h u ≤ q.h E.seed)

instance (q : Scale) (E : PrizeFlow.Set) : Decidable (admissible q E) := by
  unfold admissible;infer_instance

def groups (q : Scale) (G : Graph) :=
  (List.range G.n).flatMap fun v =>
    (words (List.range G.n) (min G.n q.cap)).map (PrizeFlow.Set.mk v)

def directTest (q : Scale) (G : Graph) : Option Connection :=
  ((groups q G).find? (fun E => decide (admissible q E ∧
    (steiner G E.seed E.nodes).cost ≤ explicit.alpha * total q.h E.rest))).map
      (fun E => ⟨E,steiner G E.seed E.nodes⟩)

structure Accepts (q : Scale) (G : Graph) (c : Connection) : Prop where
  valid : c.ends.nodes ⊆ List.range G.n
  size : c.ends.rest.length ≤ q.cap
  allowed : admissible q c.ends
  minimum : Minimum G c.ends.nodes c.path
  cheap : c.path.cost ≤ explicit.alpha * total q.h c.ends.rest

def Rejects (q : Scale) (G : Graph) :=
  ∀ E : PrizeFlow.Set, E.nodes ⊆ List.range G.n → E.rest.length ≤ q.cap →
    admissible q E → ∀ t, Joins G E.nodes t → explicit.alpha * total q.h E.rest < t.cost

variable {q : Scale} {G : Graph} {us : List Nat} {E : PrizeFlow.Set} {c : Connection}
  {t : Tree} {u : Nat}

theorem Labeled.sub (lab : Labeled q G us) : us ⊆ List.range G.n :=
  fun _ h => List.mem_range.mpr (lab.mem _ h).1

theorem Labeled.each (lab : Labeled q G us) (ok : q.Valid G) (hu : u ∈ us) :
    0 < q.h u ∧ q.h u ≤ q.upper := ok.2.2.2 _ (lab.mem _ hu)

theorem Labeled.away (lab : Labeled q G us) (ok : q.Valid G) : q.root ∉ us := by
  intro yes
  have := (lab.each ok yes).1
  have := ok.2.1
  grind

theorem group_spec (mem : E ∈ groups q G) :
    E.nodes ⊆ List.range G.n ∧ E.rest.length ≤ q.cap := by
  obtain ⟨v,hv,he⟩ := List.mem_flatMap.mp mem
  obtain ⟨vs,hvs,rfl⟩ := List.mem_map.mp he
  obtain ⟨sub,len⟩ := words_iff.mp hvs
  exact ⟨List.cons_subset.mpr ⟨hv,sub⟩,Nat.le_trans len (Nat.min_le_right _ _)⟩

theorem group_cover (valid : E.nodes ⊆ List.range G.n) (size : E.rest.length ≤ q.cap)
    (allow : admissible q E) : E ∈ groups q G := by
  obtain ⟨v,sub⟩ := List.cons_subset.mp valid
  have len := length_subset (List.nodup_cons.mp allow.1).2 sub
  rw [List.length_range] at len
  exact List.mem_flatMap.mpr ⟨_,v,List.mem_map.mpr
    ⟨_,words_iff.mpr ⟨sub,Nat.le_min.mpr ⟨len,size⟩⟩,rfl⟩⟩

theorem accepts (conn : Connected G) (yes : directTest q G = some c) : Accepts q G c := by
  obtain ⟨E,hit,rfl⟩ := Option.map_eq_some_iff.mp yes
  obtain ⟨valid,len⟩ := group_spec (List.mem_of_find?_eq_some hit)
  have result := List.find?_some hit
  simp only [decide_eq_true_eq] at result
  obtain ⟨legal,price⟩ := result
  exact ⟨valid,len,legal,steiner_spec conn List.mem_cons_self valid,price⟩

theorem rejects (conn : Connected G) (no : directTest q G = none) : Rejects q G := by
  intro E valid size allow t h
  have miss := List.find?_eq_none.mp (Option.map_eq_none_iff.mp no) E (group_cover valid size allow)
  have le := (steiner_spec conn List.mem_cons_self valid).optimal _ h
  simp only [decide_eq_true_eq] at miss
  apply Classical.byContradiction
  intro bad
  exact miss ⟨allow,Rat.le_trans le (by grind)⟩

theorem groups_size (q : Scale) (G : Graph) :
    (groups q G).length ≤ G.n * (G.n+1)^q.cap := by
  let ws := words (List.range G.n) (min G.n q.cap)
  have eq (vs : List Nat) :
      (vs.flatMap (fun v => ws.map (PrizeFlow.Set.mk v))).length = vs.length * ws.length := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [groups,eq,List.length_range]
  apply Nat.mul_le_mul_left
  apply Nat.le_trans (words_size _ _)
  rw [List.length_range]
  exact Nat.pow_le_pow_right (by omega) (Nat.min_le_right _ _)

end KMST.Test
