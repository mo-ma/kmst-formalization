import KMST.Seed
import KMST.Test.Lists

/-! The threshold of Section 7.1. Greedy growth from every root gives a
minimum-bottleneck k-tree, so no sorting or connectivity oracle is needed. -/
namespace KMST.IntegerCosts
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [knobs : Tuning]
open Seed

def peak (t : Tree) := t.edges.foldl (fun q e => max q e.weight) (0 : Rat)

theorem peak_le {t : Tree} {x : Rat} :
    peak t ≤ x ↔ 0 ≤ x ∧ ∀ e ∈ t.edges, e.weight ≤ x := by
  suffices h : ∀ (es : List Edge) (q : Rat),
      es.foldl (fun r e => max r e.weight) q ≤ x ↔ q ≤ x ∧ ∀ e ∈ es, e.weight ≤ x from
    h _ _
  intro es
  induction es with
  | nil => simp
  | cons e es ih =>
    intro q
    rw [List.foldl_cons,ih,List.forall_mem_cons,Rat.max_def]
    split <;> grind

theorem peak_spec (t : Tree) :
    0 ≤ peak t ∧ ∀ e ∈ t.edges, e.weight ≤ peak t :=
  peak_le.mp Rat.le_refl

theorem peak_cost (t : Tree) : peak t ≤ t.cost :=
  peak_le.mpr ⟨t.nonneg,fun _ h => edge_le_total h⟩

theorem sum_le (es : List Edge) (x : Rat) (h : ∀ e ∈ es, e.weight ≤ x) :
    total Edge.weight es ≤ (es.length : Rat) * x := by
  induction es with
  | nil => simp [total]
  | cons e es ih =>
    obtain ⟨he,hs⟩ := List.forall_mem_cons.mp h
    have := ih hs
    rw [total,List.length_cons,Rat.natCast_add]
    grind

variable {G : Graph} {k : Nat} {t : Tree} {r : Nat}

private theorem grows (ht : Feasible G k t) (hr : r ∈ t.vertices) (m : Nat)
    (cur : Tree) (inside : r ∈ cur.vertices) (room : cur.vertices.length + m ≤ k)
    (cheap : peak cur ≤ peak t) : peak (grow G m cur).1 ≤ peak t := by
  induction m generalizing cur with
  | zero => exact cheap
  | succ m ih =>
    have small : cur.vertices.length < t.vertices.length := by rw [ht.quota];omega
    obtain ⟨v,hv,away⟩ := ht.tree.outside small
    obtain ⟨e,he,cut⟩ := ht.tree.crossing (S := fun a => decide (a ∈ cur.vertices))
      hr hv (by simp [inside,away])
    have mem := ht.tree.in_graph he
    have witness : ∃ f ∈ G.oriented, Exits cur.vertices f ∧ f.weight ≤ peak t := by
      by_cases h : e.u ∈ cur.vertices
      · exact ⟨e,mem,⟨h,fun bad => cut (by simp [h,bad])⟩,(peak_spec t).2 e he⟩
      · have other : e.v ∈ cur.vertices := by
          apply Classical.byContradiction
          intro bad
          exact cut (by simp [h,bad])
        exact ⟨e.flip,Graph.flip_mem mem,⟨other,h⟩,(peak_spec t).2 e he⟩
    obtain ⟨f,hf,ex,le⟩ := witness
    have spec := scan_spec cur.vertices G.oriented
    rw [grow]
    cases h : (scan cur.vertices G.oriented).1 <;> rw [h] at spec
    · exact False.elim (spec f hf ex)
    · rename_i a
      apply ih ⟨a.v :: cur.vertices,a :: cur.edges⟩ (List.mem_cons_of_mem _ inside)
      · simp only [List.length_cons];omega
      exact peak_le.mpr ⟨(peak_spec t).1,List.forall_mem_cons.mpr
        ⟨Rat.le_trans (spec.2.2 f hf ex) le,(peak_le.mp cheap).2⟩⟩

def trials (G : Graph) (k : Nat) :=
  (List.range G.n).map fun r => (fromRoot G k r).1

def anchor (G : Graph) (k : Nat) :=
  (Test.least peak (trials G k)).getD ⟨[],[]⟩

def tau (G : Graph) (k : Nat) := peak (anchor G k)

theorem threshold (conn : Connected G) (pos : 0 < k) (cap : k ≤ G.n) :
    Feasible G k (anchor G k) ∧ ∀ u, Feasible G k u → tau G k ≤ peak u := by
  have first : (fromRoot G k 0).1 ∈ trials G k :=
    List.mem_map.mpr ⟨0,List.mem_range.mpr (by omega),rfl⟩
  obtain ⟨y,eq,_⟩ := Test.has_least peak first
  obtain ⟨mem,best⟩ := Test.least_some eq
  unfold tau anchor
  rw [eq,Option.getD_some]
  constructor
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp mem
    obtain ⟨s,hs⟩ := conn
    exact (root_spec (t := s) pos hs.tree (hs.spans (List.mem_range.mp hr))
      (by rw [hs.quota];exact cap)).1
  · intro u hu
    have ne : u.vertices ≠ [] := by
      intro h
      have := hu.quota
      simp [h] at this
      omega
    obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ ne
    have key : (fromRoot G k r).1 ∈ trials G k :=
      List.mem_map.mpr ⟨r,List.mem_range.mpr (hu.tree.valid _ hr),rfl⟩
    exact Rat.le_trans (best _ key) (grows hu hr (k-1) ⟨[r],[]⟩ (by simp)
      (by simp;omega) (peak_le.mpr ⟨(peak_spec u).1,by simp⟩))

end KMST.IntegerCosts
