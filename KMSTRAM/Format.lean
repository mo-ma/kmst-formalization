import KMSTRAM.Keys
import KMST.Bit.Input

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

def edge (e : Edge) := Data.pair (.atom e.u) (.pair (.atom e.v) (fraction e.weight))
def tree (t : Tree) := Data.pair (row Data.atom t.vertices) (row edge t.edges)
def graph (G : Graph) := Data.pair (.atom G.n) (row edge G.edges)
def packed (l : List Edge) := row Data.atom (l.flatMap Edge.encode)

variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {a : ι → Nat} {e : ι → Edge} {es : ι → List Edge}

theorem Value.word (v : Value src x a) (cap : ∀ i, a i ≤ span (src i)) :
    Fast src x (fun i => .atom (a i)) := by
  refine v.run.byDigits v.size Data.atom (fun _ n => n) (Fast.const _ _ 0) ?_
  let arg (j : Positions a) := Data.pair (x j.1) (.pair (wide (high a j)) (.atom (high a j / 2)))
  have l := Fast.id (fun j : Positions a => src j.1) arg
  have small (j : Positions a) : high a j ≤ span (src j.1) := Nat.le_trans (high_le a j) (cap j.1)
  have twice := (Fast.const _ _ 2).raw l.snd.snd .mul (by
    intro j
    change 2*(high a j/2) ≤ _
    have := small j
    omega)
  have val := twice.raw l.snd.fst.halfLow.fst .add (by
    intro j
    change 2*(high a j/2)+high a j%2 ≤ _
    have := small j
    omega)
  exact val.congr (by intro j;exact congrArg Data.atom (by omega : 2*(high a j/2)+high a j%2=high a j))

theorem Fast.getEdge (h : Fast src x (fun i => packed (e i :: es i)))
    (mem : ∀ i, (e i).weight.num.natAbs ∈ src i ∧ (e i).weight.den ∈ src i) :
    Fast src x (fun i => .pair (edge (e i)) (packed (es i))) := by
  simp only [packed,List.flatMap_cons,Edge.encode,List.cons_append,List.nil_append] at h
  have u := h.uncons
  have v := u.snd.uncons
  have n := v.snd.uncons
  have d := n.snd.uncons
  have top := Value.input n.fst (fun i => (mem i).1)
  have bot := Value.input d.fst (fun i => (mem i).2)
  have val : Fraction src x (fun i => (e i).weight) := by
    refine Fraction.of_parts (Signed.nat top) bot ?_ (fun _ => rfl)
    intro i
    have nn := (e i).nonneg
    rw [Rat.le_iff] at nn
    change (0:Int) * _ ≤ (e i).weight.num * 1 at nn
    rw [Int.zero_mul,Int.mul_one] at nn
    exact (Int.natAbs_of_nonneg nn).symm
  exact (u.fst.pair (v.fst.pair val.run)).pair d.snd

theorem Fast.putEdge (h : Fast src x (fun i => edge (e i)))
    (mem : ∀ i, (e i).weight.num.natAbs ∈ src i ∧ (e i).weight.den ∈ src i) :
    Fast src x (fun i => row Data.atom (e i).encode) := by
  unfold edge at h
  have val : Fraction src x (fun i => (e i).weight) :=
    ⟨h.snd.snd,(Bound.input _).mono (fun i => width_le (word_bound (mem i).1)),
      (Bound.input _).mono (fun i => width_le (word_bound (mem i).2))⟩
  have top := val.num.abs.word (fun i => span_mem (mem i).1)
  have bot := val.den.word (fun i => span_mem (mem i).2)
  have nil := Fast.nil src x Data.atom
  have d := Fast.cons (a := fun i => (e i).weight.den) bot nil (Bound.const _ 0)
  have n := Fast.cons (a := fun i => (e i).weight.num.natAbs) top d (Bound.const _ 1)
  have v := Fast.cons (a := fun i => (e i).v) h.snd.fst n (Bound.const _ 2)
  exact Fast.cons (a := fun i => (e i).u) h.fst v (Bound.const _ 3)

theorem Fast.parseEdges (h : Fast src x (fun i => packed (es i)))
    (count : Fast src x (fun i => .atom (es i).length))
    (bound : Bound src (fun i => (es i).length))
    (mem : ∀ i, ∀ b ∈ es i, b.weight.num.natAbs ∈ src i ∧ b.weight.den ∈ src i) :
    Fast src x (fun i => row edge (es i)) := by
  let rest i k := (es i).drop k
  let s i k := packed (rest i k)
  let t i k := row edge (rest i k)
  have view (j : Slots es) : rest j.1 j.2.val = item es j :: rest j.1 (j.2.val+1) :=
    (List.getElem_cons_drop j.2.isLt).symm
  have get : Fast (fun j : Slots es => src j.1) (fun j => s j.1 j.2.val)
      (fun j => .pair (edge (item es j)) (s j.1 (j.2.val+1))) := by
    have id := Fast.id (fun j : Slots es => src j.1) (fun j => s j.1 j.2.val)
    have parts := id.congr (z := fun j => packed (item es j :: rest j.1 (j.2.val+1)))
      (fun j => congrArg packed (view j))
    exact parts.getEdge (fun j => mem j.1 _ (item_mem es j))
  have all := count.recurse bound s t
    (h.congr (by intro i;simp [s,rest])) get.snd
    ((Fast.nil _ _ edge).congr (by intro i;simp [t,rest])) (by
      have env := Fast.id (fun j : Slots es => src j.1)
        (fun j => Data.pair (s j.1 j.2.val) (row edge (rest j.1 (j.2.val+1))))
      have tail := (bound.pull (fun j : Slots es => j.1)).mono
        (v := fun j => (rest j.1 (j.2.val+1)).length) (by simp [rest])
      refine (Fast.cons (a := item es) (env.fst.comp get.fst) env.snd tail).congr ?_
      exact fun j => congrArg (row edge) (view j).symm)
  exact all.congr (by intro i;simp [t,rest])

theorem source_edge {G : Graph} {b : Edge} (k : Nat) (h : b ∈ G.oriented) :
    b.weight.num.natAbs ∈ G.encode k ∧ b.weight.den ∈ G.encode k := by
  have raw {v : Edge} (hv : v ∈ G.edges) :
      v.weight.num.natAbs ∈ G.encode k ∧ v.weight.den ∈ G.encode k := by
    have sub : v.encode ⊆ G.encode k := fun _ ht =>
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_flatMap.mpr ⟨v,hv,ht⟩)))
    exact ⟨sub (by simp [Edge.encode]),sub (by simp [Edge.encode])⟩
  rcases List.mem_append.mp h with left|right
  · exact raw left
  obtain ⟨c,hc,rfl⟩ := List.mem_map.mp right
  exact raw (v := c) hc

theorem Instance.edge_count : Bound input (fun i => i.G.edges.length) := by
  refine (Bound.input _).mono ?_
  intro i
  apply Nat.le_trans _ (length_le_bits _)
  rw [input,encoding_length]
  omega

theorem Instance.graph_data : Fast input data (fun i => graph i.G) := by
  refine header.fst.pair (Fast.parseEdges (es := fun i : Instance => i.G.edges)
    edges.snd edges.fst edge_count ?_)
  intro i b hb
  exact source_edge (G := i.G) i.k (List.mem_append_left _ hb)

theorem Fast.writeTree {t : ι → Tree} {G : ι → Graph} {k : ι → Nat}
    (h : Fast src x (fun i => tree (t i))) (feas : ∀ i, Feasible (G i) (k i) (t i))
    (orig : ∀ i, src i = (G i).encode (k i)) (cap : Bound src k) :
    Fast src x (fun i => words (t i).encode) := by
  have len : Bound src (fun i => (t i).vertices.length) :=
    cap.mono (fun i => Nat.le_of_eq (feas i).quota)
  let es (i : ι) := (t i).edges
  have size : Bound src (fun i => (es i).length) :=
    len.mono (by intro i;rw [(feas i).tree.count];unfold es;omega)
  have four : Bound (fun j : Slots es => src j.1)
      (fun j => (item es j).encode.length) := Bound.const _ 4
  unfold tree at h
  have tail := h.snd.flatMap size Data.atom (fun _ => Edge.encode) four (by
    have arg := Fast.id (fun j : Slots es => src j.1)
      (fun j => .pair (x j.1) (edge (item es j)))
    refine arg.snd.putEdge ?_
    intro j
    rw [orig]
    exact source_edge (G := G j.1) _ ((feas j.1).tree.in_graph (item_mem es j)))
  exact (h.fst.append len tail (size.flat (fun _ => Edge.encode) four)).congr
    (fun _ => row_words _)

theorem fromTree (h : Fast Instance.input Instance.data (fun i => tree i.answer)) :
    Realized :=
  h.writeTree (G := Instance.G) (k := Instance.k)
    (fun i => (Test.approximation i.conn i.pos i.cap).1) (fun _ => rfl)
    (Instance.nBound.mono Instance.cap)

end KMST.RAM
