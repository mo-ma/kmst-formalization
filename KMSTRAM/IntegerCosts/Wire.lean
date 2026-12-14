import KMSTRAM.PrizeOutput

namespace KMST.RAM
open WordRAM

theorem baseFits (xs : List Nat) : FitsBase (wordSize 1 xs) xs := by
  unfold FitsBase span wordSize
  rw [Nat.one_mul]
  exact Nat.lt_log2_self

end KMST.RAM

/-!
# k-MST with logarithmic machine words

The input is n, k, m followed by m edge records. Endpoints use one word
each. An integer in a rational weight is a count followed by that many
binary digits in little-endian order. Zero uses the empty digit list.
There is no advice or precomputed bound in the header. The output starts
with the k vertices and continues with edge records in the same format.

The wire format is shared by the rounded one-purchase algorithm
and the original-cost two-tree algorithm. Both output original labels.
-/

namespace KMST.RAM.Short
open WordRAM Driver
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [knobs : Tuning]

/-- Each digit occupies one cell. The first cell holds the number of digits. -/
def digits (a : Nat) := width a :: binary a
def record (b : Edge) : List Nat :=
  b.u :: b.v :: (digits b.weight.num.natAbs ++ digits b.weight.den)
def input (G : Graph) (k : Nat) :=
  G.n :: k :: G.edges.length :: G.edges.flatMap record
def output (t : Tree) := t.vertices ++ t.edges.flatMap record

def wire (i : Instance) := input i.G i.k
def datum (i : Instance) := words (wire i)

private theorem digitFacts (a : Nat) :
    bits (binary a) = width a ∧ ∀ x ∈ binary a, x < 2 := by
  by_cases h : a = 0
  · simp [h,bits]
  obtain ⟨eq,lt⟩ := digitFacts (a / 2)
  rw [width_succ h,binary_pos h,bits,eq]
  have val : (a%2).log2 = 0 := by
    rcases (show a%2 = 0 ∨ a%2 = 1 by omega) with e|e <;> rw [e] <;> decide
  exact ⟨by omega,List.forall_mem_cons.mpr ⟨by omega,lt⟩⟩
termination_by a
decreasing_by omega

private theorem digitLength (a : Nat) :
    a.log2 + 1 ≤ bits (digits a) ∧ bits (digits a) ≤ 2 * (a.log2 + 1) := by
  unfold digits
  rw [bits,(digitFacts a).1]
  by_cases z : a = 0
  · subst a; rw [width_zero]; decide
  have sm : (width a).log2 < width a :=
    (Nat.log2_lt (by rw [width_log z]; omega)).mpr Nat.lt_two_pow_self
  rw [width_log z] at *
  omega

private theorem edgesSize (es : List Edge) :
    bits (es.flatMap Edge.encode) ≤ bits (es.flatMap record) ∧
    bits (es.flatMap record) ≤ 2 * bits (es.flatMap Edge.encode) := by
  induction es with
  | nil => simp [bits]
  | cons e es ih =>
    rw [List.flatMap_cons,List.flatMap_cons,bits_append,bits_append]
    have := digitLength e.weight.num.natAbs
    have := digitLength e.weight.den
    simp only [Edge.encode,record,bits,bits_append]
    omega

theorem inputSize (G : Graph) (k : Nat) :
    bits (G.encode k) ≤ bits (input G k) ∧ bits (input G k) ≤ 2 * bits (G.encode k) := by
  have := edgesSize G.edges
  simp only [input,Graph.encode,bits]
  omega

theorem oldSize (i : Instance) : bits i.input ≤ bits (wire i) := (inputSize _ _).1

private theorem countEdges (i : Instance) : i.G.edges.length ≤ bits i.input := by
  have h := length_le_bits i.input
  rw [Instance.input,encoding_length] at h
  unfold Instance.input
  omega

private theorem digitSmall {a x : Nat} {xs : List Nat} (ha : a ∈ xs)
    (hx : x ∈ digits a) : x ≤ bits xs := by
  rcases List.mem_cons.mp hx with rfl|h
  · exact width_le (word_bound ha)
  have := (digitFacts a).2 _ h
  have := List.length_pos_of_mem ha
  have := length_le_bits xs
  omega

theorem cell_le (i : Instance) : ∀ x ∈ wire i, x ≤ bits i.input := by
  have hn : i.G.n ≤ bits i.input := vertices_le_bits i.conn i.k
  refine List.forall_mem_cons.mpr ⟨hn,List.forall_mem_cons.mpr
    ⟨Nat.le_trans i.cap hn,List.forall_mem_cons.mpr ⟨countEdges i,?_⟩⟩⟩
  intro x hx
  obtain ⟨e,he,inside⟩ := List.mem_flatMap.mp hx
  have endpt := i.G.endpoints _ he
  have src := source_edge (G := i.G) i.k (List.mem_append_left _ he)
  rcases List.mem_cons.mp inside with rfl|tail
  · omega
  rcases List.mem_cons.mp tail with rfl|h
  · omega
  rcases List.mem_append.mp h with top|bot
  · exact digitSmall src.1 top
  · exact digitSmall src.2 bot

theorem span_le (i : Instance) : span (wire i) ≤ 3 * bits i.input + 2 := by
  have mx (l : List Nat) (h : ∀ x ∈ l, x ≤ bits i.input) :
      l.foldr max 0 ≤ bits i.input := by
    induction l with
    | nil => exact Nat.zero_le _
    | cons a l ih =>
      obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp h
      rw [List.foldr_cons]
      exact Nat.max_le.mpr ⟨ha,ih hl⟩
  have := mx _ (cell_le i)
  have := length_le_bits (wire i)
  have sz : bits (wire i) ≤ 2 * bits i.input := (inputSize _ _).2
  unfold span
  omega

/-! ## Reading and writing short edge records -/

section
variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {a : ι → Nat} {ys : ι → List Nat} {e : ι → Edge} {es : ι → List Edge}

private theorem readDigits
    (h : Fast src x (fun i => row Data.atom (digits (a i) ++ ys i)))
    (cap : Bound src (fun i => (digits (a i) ++ ys i).length)) :
    Value src x a ∧ Fast src x (fun i => row Data.atom (ys i)) ∧
    Bound src (fun i => (ys i).length) := by
  simp only [digits, List.cons_append] at h cap
  have split := h.uncons
  have wt : Bound src (fun i => width (a i)) := cap.mono (by intro i; simp [width]; omega)
  have rest := split.snd.drop split.fst wt (by simp [width])
  have front := split.snd.take split.fst (cap.mono (by simp))
  exact ⟨⟨front.congr (by simp [width,wide]),wt⟩,rest.congr (by simp [width]),
    cap.mono (by intro i; simp only [List.length_cons,List.length_append]; omega)⟩

private theorem readOne
    (h : Fast src x (fun i => row Data.atom (record (e i) ++ ys i)))
    (cap : Bound src (fun i => (record (e i) ++ ys i).length)) :
    Fast src x (fun i => .pair (edge (e i)) (row Data.atom (ys i))) := by
  simp only [record,List.cons_append,List.append_assoc] at h cap
  have u := h.uncons
  have v := u.snd.uncons
  obtain ⟨num,rest,rc⟩ := readDigits (a := fun i => (e i).weight.num.natAbs)
    (ys := fun i => digits (e i).weight.den ++ ys i) v.snd
    (cap.mono (by intro i; simp only [List.length_cons]; omega))
  obtain ⟨den,tail,_⟩ := readDigits (a := fun i => (e i).weight.den) (ys := ys) rest rc
  have val : Fraction src x (fun i => (e i).weight) := by
    refine Fraction.of_parts (Signed.nat num) den ?_ (fun _ => rfl)
    exact fun i => (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (e i).nonneg)).symm
  exact (u.fst.pair (v.fst.pair val.run)).pair tail

def stream (l : List Edge) := row Data.atom (l.flatMap record)

theorem readEdges (h : Fast src x (fun i => stream (es i)))
    (count : Fast src x (fun i => .atom (es i).length))
    (bound : Bound src (fun i => (es i).length))
    (cap : Bound src (fun i => ((es i).flatMap record).length)) :
    Fast src x (fun i => row edge (es i)) := by
  let rest i k := (es i).drop k
  let s i k := stream (rest i k)
  let t i k := row edge (rest i k)
  have view (j : Slots es) : rest j.1 j.2.val = item es j :: rest j.1 (j.2.val+1) :=
    (List.getElem_cons_drop j.2.isLt).symm
  have get : Fast (fun j : Slots es => src j.1) (fun j => s j.1 j.2.val)
      (fun j => .pair (edge (item es j)) (s j.1 (j.2.val+1))) := by
    have id := Fast.id (fun j : Slots es => src j.1) (fun j => s j.1 j.2.val)
    have parts := id.congr (z := fun j => stream (item es j :: rest j.1 (j.2.val+1)))
      (fun j => congrArg stream (view j))
    simp only [stream,List.flatMap_cons] at parts
    refine readOne (e := item es) (ys := fun j => (rest j.1 (j.2.val+1)).flatMap record)
      parts ((cap.pull (fun j : Slots es => j.1)).mono ?_)
    intro j
    have eq := congrArg (fun l => (List.flatMap record l).length)
      (List.take_append_drop j.2.val (es j.1))
    change _ ≤ ((es j.1).flatMap record).length
    dsimp only at eq
    rw [List.flatMap_append,List.length_append] at eq
    have v := view j
    unfold rest at v
    rw [v,List.flatMap_cons] at eq
    unfold rest
    exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_of_eq eq)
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

private theorem putDigits (h : Value src x a) :
    Fast src x (fun i => row Data.atom (digits (a i))) :=
  Fast.cons (a := fun i => width (a i)) (xs := fun i => binary (a i))
    h.run.width h.run h.size

theorem putOne (h : Fast src x (fun i => edge (e i))) (s : Space src x) :
    Fast src x (fun i => row Data.atom (record (e i))) := by
  unfold edge at h
  have f := h.snd.snd.price s
  have top := putDigits f.num.abs
  have bot := putDigits f.den
  have val := top.append (top.len s) bot (bot.len s)
  have rhs := Fast.cons (a := fun i => (e i).v) h.snd.fst val (val.len s)
  exact Fast.cons (a := fun i => (e i).u) h.fst rhs (rhs.len s)

theorem putTree {t : ι → Tree} (h : Fast src x (fun i => tree (t i))) (s : Space src x) :
    Fast src x (fun i => row Data.atom (output (t i))) := by
  unfold tree at h
  let els i := (t i).edges
  have tail := h.snd.dflatMap s (fun _ => Data.atom) (fun _ => record)
    (putOne (e := item els) (Fast.id _ _).snd (h.snd.slots s))
  exact h.fst.append (h.fst.len s) tail (tail.len s)
end

theorem original : Fast wire datum (fun i => row Data.atom (wire i)) :=
  (Fast.id wire datum).congr (fun i => (row_words (wire i)).symm)

theorem header : Fast wire datum (fun i => .pair (.atom i.G.n)
    (row Data.atom (i.k :: i.G.edges.length :: i.G.edges.flatMap record))) := by
  have h := original
  unfold wire input at h
  exact h.uncons

theorem nBound : Bound wire (fun i => i.G.n) :=
  (Bound.input wire).mono (fun i => Nat.le_trans (vertices_le_bits i.conn i.k) (oldSize i))

theorem edge_count : Bound wire (fun i => i.G.edges.length) :=
  (Bound.input wire).mono (fun i => Nat.le_trans (countEdges i) (oldSize i))

theorem quota : Fast wire datum (fun i => .atom i.k) := header.snd.uncons.fst
theorem inputSpace : Space wire datum := Space.words wire

theorem graph_data : Fast wire datum (fun i => graph i.G) := by
  have parts := header.snd.uncons.snd.uncons
  exact header.fst.pair (readEdges (es := fun i : Instance => i.G.edges)
    parts.snd parts.fst edge_count (parts.snd.len inputSpace))

theorem start : GraphRun wire datum Instance.G := ⟨graph_data,nBound,inputSpace⟩

/-! ## Adapting the outer driver

The original seed and comparison lemmas are specialized to Instance.input.
Here they run on wire, with the same cost functions and greedy seed.
-/

open Seed
section
variable {ι : Type} {inst : ι → Instance} {x : ι → Data} {t : ι → Tree}
  {ts : ι → List Tree}

theorem cost
    (h : Fast (fun i => wire (inst i)) x (fun i => tree (t i)))
    (valid : ∀ i, Feasible (inst i).G (inst i).k (t i)) :
    Fraction (fun i => wire (inst i)) x (fun i => (t i).cost) := by
  have len : Bound (fun i => wire (inst i)) (fun i => (t i).edges.length) := by
    refine (nBound.pull inst).mono ?_
    intro i
    have := (valid i).tree.count
    have := (valid i).quota
    have := (inst i).cap
    omega
  unfold tree at h
  exact h.snd.totalCost len (Bound.input _) (fun i e he =>
    (Bit.edge (inst i).k ((valid i).tree.in_graph he)).mono (oldSize _))

theorem cheapest
    (seed : Fast (fun i => wire (inst i)) x (fun i => tree (t i)))
    (rest : Fast (fun i => wire (inst i)) x (fun i => row tree (ts i)))
    (len : Bound (fun i => wire (inst i)) (fun i => (ts i).length))
    (valid : ∀ i, ∀ u ∈ t i :: ts i, Feasible (inst i).G (inst i).k u) :
    Fast (fun i => wire (inst i)) x (fun i => tree (KMST.choose (t i) (ts i)).1) := by
  let prev (j : Slots ts) := partialFold ts (fun _ => cheaper) t j.1 j.2.val
  let env (j : Slots ts) := Data.pair (x j.1) (.pair (tree (prev j)) (tree (item ts j)))
  let orig (j : Slots ts) := inst j.1
  have arg := Fast.id (fun j : Slots ts => wire (orig j)) env
  have old := cost arg.snd.fst (inst := orig) (by
    intro j
    apply valid j.1
    have mem := fold_mem (t j.1) ((ts j.1).take j.2.val)
    rcases List.mem_cons.mp mem with eq | tail
    · exact List.mem_cons.mpr (.inl eq)
    exact List.mem_cons_of_mem _ (List.take_subset _ _ tail))
  have new := cost arg.snd.snd (inst := orig) (fun j =>
    valid j.1 _ (List.mem_cons_of_mem _ (item_mem ts j)))
  have test := (new.lt old).choose arg.snd.fst arg.snd.snd
  have step : Fast (fun j : Slots ts => wire (orig j)) env
      (fun j => tree (cheaper (prev j) (item ts j))) := by
    refine test.congr ?_
    intro j
    unfold cheaper
    split <;> split <;> first | rfl | contradiction | omega
  have fold := rest.fold len tree (fun _ => cheaper) t seed step
  exact fold.congr (by intro i;rw [fold_cheaper])

theorem seedStep (g : Fast (fun i => wire (inst i)) x (fun i => graph (inst i).G))
    (cur : Fast (fun i => wire (inst i)) x (fun i => tree (t i)))
    (vs : Bound (fun i => wire (inst i)) (fun i => (t i).vertices.length))
    (es : Bound (fun i => wire (inst i)) (fun i => (t i).edges.length)) :
    Fast (fun i => wire (inst i)) x (fun i => tree (growOnce (inst i).G (t i))) := by
  have sz := edge_count.pull inst
  have orient := g.oriented sz
  unfold tree at cur
  let val (i : ι) := (Seed.scan (t i).vertices (inst i).G.oriented).1
  have opt := cur.fst.scan orient vs ((sz.add sz).mono (by simp [Graph.oriented]))
    (fun i _ h => (Bit.edge (inst i).k h).mono (oldSize _))
  refine opt.isSome.casesOn ?_ ?_
  · let ix (j : {i // (val i).isSome}) := j.val
    have e := (opt.pull ix).get (fun j => j.property)
    let b (j : {i // (val i).isSome}) := (val j.val).get j.property
    have first := Fast.cons (a := fun j => (b j).v) e.snd.fst (cur.fst.pull ix) (vs.pull ix)
    have second := Fast.cons (a := b) e (cur.snd.pull ix) (es.pull ix)
    refine (first.pair second).congr ?_
    intro j
    have eq : (Seed.scan (t j.val).vertices (inst j.val).G.oriented).1 = Option.some (b j) :=
      (Option.some_get j.property).symm
    conv => rhs;rw [growOnce,eq]
    rfl
  · let ix (j : {i // ¬(val i).isSome}) := j.val
    refine (cur.pull ix).congr ?_
    intro j
    have eq : (Seed.scan (t j.val).vertices (inst j.val).G.oriented).1 = none :=
      Option.not_isSome_iff_eq_none.mp j.property
    rw [growOnce,eq]
    rfl

end

theorem growTree {ι : Type} {inst : ι → Instance} {x : ι → Data} {r : ι → Nat}
    (g : Fast (fun i => wire (inst i)) x (fun i => graph (inst i).G))
    (k : Fast (fun i => wire (inst i)) x (fun i => .atom (inst i).k))
    (root : Fast (fun i => wire (inst i)) x (fun i => .atom (r i))) :
    Fast (fun i => wire (inst i)) x (fun i => tree (fromRoot (inst i).G (inst i).k (r i)).1) := by
  let src (i : ι) := wire (inst i)
  let n (i : ι) := (inst i).k-1
  let state (i : ι) (j : Nat) := (Seed.grow (inst i).G j ⟨[r i],[]⟩).1
  have cap := (nBound.mono Instance.cap).pull inst
  have bound : Bound src n := cap.mono (fun _ => Nat.sub_le _ _)
  have steps := k.sub (Fast.const _ _ 1) cap
  have one := Fast.cons (a := r) root (Fast.nil _ _ Data.atom) (Bound.const _ 0)
  refine steps.iterate bound tree state (one.pair (Fast.nil _ _ edge)) ?_
  let ix (j : Steps n) := j.1
  let cur (j : Steps n) := state j.1 j.2.val
  have arg := Fast.id (fun j : Steps n => src j.1)
    (fun j => Data.pair (x j.1) (tree (cur j)))
  have vs : Bound (fun j : Steps n => src j.1) (fun j => (cur j).vertices.length) :=
    (bound.pull ix).mono (fun j => Nat.le_trans (grow_length _ _ _).1 j.2.isLt)
  have es : Bound (fun j : Steps n => src j.1) (fun j => (cur j).edges.length) :=
    (bound.pull ix).mono (fun j => Nat.le_trans (grow_length _ _ _).2 (Nat.le_of_lt j.2.isLt))
  have inc := seedStep (arg.fst.comp (g.pull ix))
    (inst := fun j : Steps n => inst j.1) arg.snd vs es
  exact inc.congr (fun _ => congrArg tree (grow_succ _ _ _).symm)

theorem root_bound : Bound wire (fun i => (otherRoots i.G.n).length) :=
  nBound.mono (by simp [otherRoots])

theorem roots : Fast wire datum (fun i => row Data.atom (otherRoots i.G.n)) := by
  let ns (i : Instance) := List.range (i.G.n-1)
  have len : Bound wire (fun i => (ns i).length) := nBound.mono (by simp [ns])
  have n := header.fst.sub (Fast.const _ _ 1) nBound
  have list := n.range (nBound.mono (fun _ => Nat.sub_le _ _))
  refine list.map len Data.atom (fun _ => Nat.succ) ?_
  have arg := Fast.id (fun j : Slots ns => wire j.1)
    (fun j => .pair (datum j.1) (.atom (item ns j)))
  exact arg.snd.succ ((nBound.pull (fun j : Slots ns => j.1)).mono (by
    intro j
    have h : item ns j < j.1.G.n-1 := List.mem_range.mp (item_mem ns j)
    omega))

theorem seed_fast : Fast wire datum (fun i => tree i.seed) := by
  let rs (i : Instance) := otherRoots i.G.n
  let f (i : Instance) (r : Nat) := (fromRoot i.G i.k r).1
  have first : Fast wire datum (fun i => tree (f i 0)) :=
    growTree graph_data (inst := _root_.id) quota (Fast.const _ _ 0)
  have rest := roots.map root_bound tree f (by
    let ix (j : Slots rs) := j.1
    have arg := Fast.id (fun j : Slots rs => wire j.1)
      (fun j => .pair (datum j.1) (.atom (item rs j)))
    exact growTree (arg.fst.comp (graph_data.pull ix)) (inst := ix)
      (arg.fst.comp (quota.pull ix)) arg.snd)
  refine cheapest first (inst := _root_.id) rest (root_bound.mono (by simp)) ?_
  intro i u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact Instance.from_root i (Nat.lt_of_lt_of_le i.pos i.cap)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hr
  have small := List.mem_range.mp hn
  apply Instance.from_root i
  omega

/-! ## Logarithmic word width, measured in the original input size

K and e are the same constants in the time envelope and in the width.
The constant contribution of K is its binary length.
-/

def wordBits (K e N : Nat) := K.log2 + 1 + e * ((N + 1).log2 + 1)

theorem room (K e N : Nat) : envelope K e N < 2 ^ wordBits K e N := by
  unfold wordBits envelope
  rw [Nat.pow_add,Nat.mul_comm e,Nat.pow_mul]
  exact Nat.lt_of_le_of_lt
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_log2_self) e))
    (Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (Nat.pow_pos (Nat.pow_pos (by decide))))

private theorem scale {K e M N : Nat} (le : M ≤ 2 * N) :
    envelope K e M + 3 * N + 2 ≤ envelope (K * 2^e + 3) (e+1) N := by
  unfold envelope
  have h : (M+1)^e ≤ 2^e * (N+1)^(e+1) := by
    have a := Nat.pow_le_pow_left (by omega : M+1 ≤ 2*(N+1)) e
    rw [Nat.mul_pow] at a
    exact Nat.le_trans a (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
  have b := Nat.le_self_pow (by omega : e+1 ≠ 0) (N+1)
  have c := Nat.mul_le_mul_left K h
  rw [Nat.add_mul, Nat.mul_assoc K]
  omega

open Bit

theorem compile {solve : Graph → Nat → Tree}
    (fast : Fast wire datum (fun i => tree (solve i.G i.k))) :
    ∃ (p : Program) (K e : Nat), p.IsDeterministic ∧
      ∀ (i : Instance) ω, ∃ t ≤ envelope K e (bits i.input),
        RunsTo (wordBits K e (bits i.input)) p (wire i) ω (output (solve i.G i.k)) t := by
  let dst (i : Instance) := output (solve i.G i.k)
  have wr := putTree fast inputSpace
  have cap : Bound wire (fun i => (dst i).length) := wr.len inputSpace
  have enc : Fast wire datum (fun i => words (dst i)) := wr.congr (fun _ => row_words _)
  obtain ⟨code,f,hf,go⟩ := enc
  obtain ⟨g,hg,out⟩ := cap
  have bill := ((((Poly.fixed 52).mul Poly.input).add hf).add
    ((Poly.fixed 42).mul hg)).add (Poly.fixed 49)
  obtain ⟨K,e,time⟩ := bill
  let A := K * 2^e + 3
  let d := e + 1
  refine ⟨wrap code,A,d,wrap_det code,?_⟩
  intro i ω
  let N := bits i.input
  let M := bits (wire i)
  let w := wordBits A d N
  have maxCost : 52*M + f M + 42*g M + 49 ≤ envelope K e M := time M
  have res : envelope K e M + 3*N + 2 ≤ envelope A d N :=
    scale (inputSize i.G i.k).2
  have fit : envelope A d N < 2^w := room A d N
  have spanOK : span (wire i) ≤ 3*N + 2 := span_le i
  have baseOK : FitsBase w (wire i) := by unfold FitsBase;omega
  have len : (wire i).length ≤ M := length_le_bits _
  have ol : (dst i).length ≤ g M := out i
  have can : f M < 2^w := by omega
  have space : 5*(wire i).length + f M + (dst i).length + 4 < 2^w := by omega
  obtain ⟨t,b,r⟩ := wrap_run (ys := dst i) (xs := wire i) (go i w baseOK can) space ω
  change t ≤ 52*(wire i).length + f M + 42*(dst i).length + 49 at b
  exact ⟨t,show t ≤ envelope A d N by omega,r⟩

/-- One program, one pair of constants, arbitrary valid rational inputs.
The run returns the very same algorithm's tree with the new serialization. -/
def Claim (solve : Graph → Nat → Tree) (factor : Rat) : Prop :=
  ∃ (p : Program) (K e : Nat), p.IsDeterministic ∧
    ∀ (G : Graph) (k : Nat), Connected G → 0 < k → k ≤ G.n →
      let N := bits (G.encode k)
      let ans := solve G k
      (∀ ω, ∃ t ≤ K * (N + 1)^e,
        RunsTo (wordBits K e N) p (input G k) ω (output ans) t) ∧
      Feasible G k ans ∧
      ∀ other, Feasible G k other → ans.cost ≤ factor * other.cost

/-! ## The encoding is unambiguous, including zero and repeated edges. -/

private def valueOf (xs : List Nat) := xs.foldr (fun d x => d + 2*x) 0

private theorem value_binary (a : Nat) : valueOf (binary a) = a := by
  by_cases z : a = 0
  · subst a; rw [binary_zero]; rfl
  rw [binary_pos z]
  change a%2 + 2*valueOf (binary (a/2)) = _
  rw [value_binary (a/2)]
  omega
termination_by a
decreasing_by omega

private theorem splitDigits {a b : Nat} {s t : List Nat}
    (h : digits a ++ s = digits b ++ t) : a = b ∧ s = t := by
  simp only [digits,List.cons_append,List.cons.injEq] at h
  obtain ⟨hd,ht⟩ := List.append_inj h.2 h.1
  exact ⟨(value_binary a).symm.trans ((congrArg valueOf hd).trans (value_binary b)),ht⟩

private theorem records_unique {es fs : List Edge}
    (h : es.flatMap record = fs.flatMap record) : es = fs := by
  induction es generalizing fs with
  | nil =>
    cases fs with
    | nil => rfl
    | cons => simp [record] at h
  | cons e es ih =>
    cases fs with
    | nil => simp [record] at h
    | cons f fs =>
      rcases e with ⟨u,v,w,hw⟩
      rcases f with ⟨u',v',w',hw'⟩
      simp only [List.flatMap_cons,record,List.cons_append,List.append_assoc,
        List.cons.injEq] at h
      obtain ⟨rfl,rfl,hd⟩ := h
      obtain ⟨hn,hd⟩ := splitDigits hd
      obtain ⟨hd,ht⟩ := splitDigits hd
      have eq : w = w' := by
        apply Rat.ext _ hd
        have h' := congrArg Int.ofNat hn
        change (w.num.natAbs : Int) = (w'.num.natAbs : Int) at h'
        rwa [Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hw),
             Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hw')] at h'
      subst w'
      rw [ih ht]

theorem input_unique {G H : Graph} {k l : Nat}
    (h : input G k = input H l) : G = H ∧ k = l := by
  rcases G with ⟨n,es,he⟩
  rcases H with ⟨m,fs,hf⟩
  simp only [input,List.cons.injEq] at h
  obtain ⟨rfl,rfl,_,eq⟩ := h
  have same := records_unique eq
  subst fs
  exact ⟨rfl,rfl⟩

theorem output_unique {G : Graph} {k : Nat} {s t : Tree}
    (hs : Feasible G k s) (ht : Feasible G k t)
    (h : output s = output t) : s = t := by
  unfold output at h
  obtain ⟨hv,he⟩ := List.append_inj h (hs.quota.trans ht.quota.symm)
  have eqEdges := records_unique he
  cases s
  cases t
  simp only at hv eqEdges
  rw [hv, eqEdges]

/-- The original WordRAM width convention is also logarithmic on these inputs. -/
theorem standard_width (c : Nat) (i : Instance) :
    wordSize c (wire i) ≤ c * ((bits i.input + 1).log2 + 3) := by
  let N := bits i.input
  have hs : span (wire i) ≤ 3*N + 2 := span_le i
  have hp : N+1 < 2^((N+1).log2 + 1) := Nat.lt_log2_self
  have bound : span (wire i) < 2^((N+1).log2 + 1 + 2) := by
    rw [Nat.pow_add]; omega
  have nz : span (wire i) ≠ 0 := by unfold span; omega
  have hx := (Nat.log2_lt nz).mpr bound
  apply Nat.mul_le_mul_left
  change (span (wire i)).log2 + 1 ≤ (N+1).log2 + 3
  omega

/-- The algorithm also satisfies the original WordRAM convention,
using the short input, its actual bit count and the short output. -/
def Standard (solve : Graph → Nat → Tree) : Prop :=
  ∃ (p : Program) (c K e : Nat), 0 < c ∧ p.IsDeterministic ∧
    ∀ (G : Graph) (k : Nat), Connected G → 0 < k → k ≤ G.n →
      let xs := input G k
      wordSize c xs ≤ c * ((bits (G.encode k) + 1).log2 + 3) ∧
      ∀ ω, ∃ t ≤ envelope K e (bits xs),
        RunsTo (wordSize c xs) p xs ω (output (solve G k)) t

theorem standard {solve : Graph → Nat → Tree}
    (fast : Fast wire datum (fun i => tree (solve i.G i.k))) : Standard solve := by
  have wr := putTree fast inputSpace
  obtain ⟨p,c,K,e,pos,det,go⟩ := general_run (src := wire)
    (dst := fun i => output (solve i.G i.k)) baseFits (wr.congr (fun _ => row_words _))
    (wr.len inputSpace)
  refine ⟨p,c,K,e,pos,det,?_⟩
  intro G k conn hp hk
  let i : Instance := ⟨G,k,conn,hp,hk⟩
  exact ⟨standard_width c i, go i⟩

end KMST.RAM.Short
