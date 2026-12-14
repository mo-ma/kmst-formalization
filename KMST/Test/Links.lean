import KMST.Test.Block

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth PrizeFlow

structure Block where
  src : Nat
  dst : Nat
  ids : List Nat
  deriving DecidableEq, Repr

def Block.nodes (a : Block) := a.src :: a.dst :: a.ids
def Block.tree (G : Graph) (a : Block) := steiner G a.src a.nodes
def Block.price (q : Scale) (G : Graph) (a : Block) :=
  (a.tree G).cost - reward * total q.h a.ids

def Block.qualified (q : Scale) (a : Block) :=
  a.ids.Nodup ∧ (∀ u ∈ a.ids, q.active u = true) ∧
    threshold q ≤ total q.h a.ids ∧ total q.h a.ids ≤ 2 * threshold q

instance (q : Scale) (a : Block) : Decidable (a.qualified q) := by
  unfold Block.qualified;infer_instance

def blocks (q : Scale) (G : Graph) :=
  ((List.range G.n).flatMap fun x => (List.range G.n).flatMap fun y =>
    (words (List.range G.n) (min G.n q.cap)).map (Block.mk x y)).filter (fun b => decide (b.qualified q))

structure Failed (q : Scale) (G : Graph) : Prop where
  conn : Connected G
  ok : q.Bounded G
  no : Rejects q G

variable {q : Scale} {G : Graph} {a : Block} {u v : Nat}

theorem blocks_spec (h : a ∈ blocks q G) :
    a.src < G.n ∧ a.dst < G.n ∧ Labeled q G a.ids ∧
    threshold q ≤ total q.h a.ids ∧ total q.h a.ids ≤ 2*threshold q := by
  obtain ⟨mem,ok⟩ := List.mem_filter.mp h
  obtain ⟨x,hx,mem'⟩ := List.mem_flatMap.mp mem
  obtain ⟨y,hy,mem''⟩ := List.mem_flatMap.mp mem'
  obtain ⟨us,hu,rfl⟩ := List.mem_map.mp mem''
  obtain ⟨nd,active,w⟩ := of_decide_eq_true ok
  exact ⟨List.mem_range.mp hx,List.mem_range.mp hy,⟨nd,
    fun _ hv => ⟨List.mem_range.mp ((words_iff.mp hu).1 hv),active _ hv⟩⟩,w⟩

theorem block_cover (ok : q.Bounded G) (src : a.src < G.n) (dst : a.dst < G.n)
    (lab : Labeled q G a.ids) (lo : threshold q ≤ total q.h a.ids)
    (hi : total q.h a.ids ≤ 2*threshold q) : a ∈ blocks q G := by
  have len := length_subset lab.nd lab.sub
  rw [List.length_range] at len
  have size := Nat.le_min.mpr ⟨len,ok.2 _ lab hi⟩
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,List.mem_range.mpr src,
    List.mem_flatMap.mpr ⟨_,List.mem_range.mpr dst,List.mem_map.mpr
      ⟨_,words_iff.mpr ⟨lab.sub,size⟩,rfl⟩⟩⟩,
    decide_eq_true ⟨lab.nd,fun _ h => (lab.mem _ h).2,lo,hi⟩⟩

theorem block_valid (h : a ∈ blocks q G) : a.nodes ⊆ List.range G.n := by
  obtain ⟨x,y,lab,_⟩ := blocks_spec h
  exact List.cons_subset.mpr ⟨List.mem_range.mpr x,List.cons_subset.mpr ⟨List.mem_range.mpr y,lab.sub⟩⟩

theorem block_tree (conn : Connected G) (h : a ∈ blocks q G) :
    Minimum G a.nodes (a.tree G) := steiner_spec conn List.mem_cons_self (block_valid h)

theorem Failed.cost (f : Failed q G) (h : a ∈ blocks q G) : 2*q.upper ≤ a.price q G := by
  obtain ⟨_,_,lab,lo,hi⟩ := blocks_spec h
  obtain ⟨tree,cover⟩ := (block_tree f.conn h).feasible
  exact f.no.full f.ok lab lo hi (t := a.tree G)
    ⟨tree,fun _ hv => cover (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv))⟩

private theorem pay (w c l b : Rat) (le : b*w ≤ 2*w) (hi : w ≤ 2*l) :
    c ≤ c-b*w+4*l := by grind

theorem Failed.original (f : Failed q G) (h : a ∈ blocks q G) :
    (a.tree G).cost ≤ a.price q G + fee q := by
  obtain ⟨_,_,lab,_,hi⟩ := blocks_spec h
  have le := Rat.mul_le_mul_of_nonneg_right reward_le (lab.nonnegative f.ok.1)
  exact pay _ _ _ _ le hi

theorem through (conn : Connected G) (h : a ∈ blocks q G)
    (hu : u ∈ a.nodes) (hv : v ∈ a.nodes) :
    Metric.distance G u v ≤ (a.tree G).cost := by
  obtain ⟨tree,cover⟩ := (block_tree conn h).feasible
  exact diameter conn tree (cover hu) (cover hv)

end KMST.Test
