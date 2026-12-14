import KMSTRAM.IntegerCosts.RoundRun

namespace KMST.RAM.Short.Preprocess
open IntegerCosts Driver
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [knobs : Tuning]

/-- Serialize the derived graph without packing a rational into a single word. -/
theorem packedData : Fast wire datum (fun i => datum (pack i)) := by
  have g := packFast
  unfold graph at g
  let es (i : Instance) := (pack i).G.edges
  have tail := g.snd.dflatMap inputSpace (fun _ => Data.atom) (fun _ => record)
    (putOne (e := item es) (Fast.id _ _).snd (g.snd.slots inputSpace))
  have third := Fast.cons (a := fun i => (es i).length) g.snd.length tail (tail.len inputSpace)
  have second := Fast.cons (a := Instance.k) quota third (third.len inputSpace)
  have head := Fast.cons (a := fun i => (pack i).G.n) g.fst second (second.len inputSpace)
  exact head.congr (fun i => row_words (wire (pack i)))

theorem packedBits : Bound wire (fun i => bits (pack i).input) := by
  have g : GraphRun wire datum (fun i => (pack i).G) := ⟨packFast,nBound,inputSpace⟩
  have m : Counter wire datum (fun i => (pack i).G.edges.length) :=
    ⟨g.data.snd.length,g.size.edges⟩
  have k : Counter wire datum Instance.k := ⟨quota,nBound.mono Instance.cap⟩
  exact (g.count.binaryCount.add (k.binaryCount.add (m.binaryCount.add g.edgeCount))).bound

/-- Charge the inner program against the original input and word width.
Its own input, including its address span, has a polynomial bound. -/
theorem rebase {y : Instance → Data} (h : Fast wire datum y) :
    Fast wire datum (fun i => y (pack i)) := by
  have inputBound : Bound wire (fun i => bits (wire (pack i))) :=
    ((Bound.const _ 2).mul packedBits).mono (fun i => (inputSize _ _).2)
  obtain ⟨code,p,⟨K,d,poly⟩,run⟩ := h
  have timeBound := (Bound.const _ K).mul ((inputBound.add (.const _ 1)).pow d)
  have spaceBound := ((Bound.const _ 3).mul packedBits).add (.const _ 2)
  obtain ⟨f,hf,le⟩ := timeBound.add spaceBound
  refine packedData.comp ⟨code,f,hf,?_⟩
  intro i w _ room
  have bill : p (bits (wire (pack i))) ≤ K * (bits (wire (pack i))+1)^d := poly _
  have spanOK := span_le (pack i)
  have joint : K * (bits (wire (pack i))+1)^d + (3 * bits (pack i).input + 2) ≤ f (bits (wire i)) := le i
  have fit : FitsBase w (wire (pack i)) := by unfold FitsBase;omega
  exact (run (pack i) w fit (by omega)).mono (by omega)

variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {s : ι → Nat} {q : ι → Rat} {e f : ι → Edge} {G : ι → Graph}

private theorem edgeEq (l : Fast src x (fun i => edge (e i)))
    (r : Fast src x (fun i => edge (f i))) (z : Space src x) :
    Decides src x (fun i => e i = f i) := by
  unfold edge at l r
  have test := (Decides.eq l.fst r.fst).and ((Decides.eq l.snd.fst r.snd.fst).and
    (Decides.priceEq (l.snd.snd.price z) (r.snd.snd.price z)))
  refine test.congr ?_
  intro i
  cases e i
  cases f i
  simp

theorem recoverFast (g : GraphRun src x G) (a : Counter src x s)
    (b : Fraction src x q) (h : Fast src x (fun i => edge (e i))) :
    Fast src x (fun i => edge (recover (G i) (s i) (q i) (e i))) := by
  have all := g.data.oriented g.size.edges
  let es i := (G i).oriented
  let ix (j : Slots es) := j.1
  have arg := Fast.id (fun j : Slots es => src j.1)
    (fun j => .pair (x j.1) (edge (item es j)))
  have z := all.slots g.space
  have mapped := convertFast ((a.pull ix).comp arg.fst) ((b.pull ix).comp arg.fst)
    (e := item es) arg.snd z
  have test := edgeEq mapped (arg.fst.comp (h.pull ix)) z
  have sel := all.find g.size.oriented (fun i v => decide (convert (s i) (q i) v = e i))
    (test.congr (fun _ => decide_eq_true_iff.symm))
  exact sel.defaultVal h

theorem restoreFast {ans : Instance → Tree} (h : Fast wire datum (fun i => tree (ans i))) :
    Fast wire datum (fun i => tree (restore i.G (i.k-1) (tau i.G i.k) (ans i))) := by
  unfold tree at h
  let es i := (ans i).edges
  refine h.fst.pair (h.snd.map (h.snd.len inputSpace) edge
    (fun i => recover i.G (i.k-1) (tau i.G i.k)) ?_)
  let ix (j : Slots es) := j.1
  have arg := Fast.id (fun j : Slots es => wire j.1)
    (fun j => .pair (datum j.1) (edge (item es j)))
  exact recoverFast (start.slots h.snd) ((sizeFast.pull ix).comp arg.fst)
    ((tauFast.pull ix).comp arg.fst) arg.snd

end KMST.RAM.Short.Preprocess
