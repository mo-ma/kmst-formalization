import KMSTRAM.BalancesSize

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.RAM
open Growth PrizeFlow Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {s u₁ : ι → Cash} {d : ι → Rat} {us vs : ι → List Nat} {v : ι → Nat}
  {E : ι → PrizeFlow.Set} {a : ι → Budget} {b : ι → Band} {bs : ι → List Band}
  {r : ι → Row} {rs : ι → List (Support.Weight Row)} {f : ι → PrizeFlow.Frame}
  {o : ι → Offer} {es : ι → List Edge} {e : ι → Edge}
  {z : ι → Alarm} {pop : ι → Population} {st : ι → PrizeFlow.State Population}

theorem Bound.poly (src : ι → List Nat) {f : Nat → Nat} (h : Bit.Poly f) :
    Bound src (fun j => f (bits (src j))) := ⟨f,h,fun _ => Nat.le_refl _⟩

def snapshot (i : Input) (k : Nat) := Bit.snapshot i oracleTest k

theorem Bound.evaluate {N : ι → Nat} {f : Nat → Nat} (b : Bound src N) (h : Bit.Poly f) :
    Bound src (fun j => f (N j)) := by
  obtain ⟨p,hp,le⟩ := b
  obtain ⟨K,d,lim⟩ := h
  refine ⟨_,(Bit.Poly.fixed K).mul ((hp.add (.fixed 1)).pow d),fun j => ?_⟩
  exact Nat.le_trans (lim _) (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.add_le_add_right (le j) 1) _))

structure PrizeInput (src : ι → List Nat) (i : ι → Input)
    (N : ι → Nat := fun j => bits (src j)) : Prop where
  cap : Bound src N
  graph : ∀ j, Bit.Source (N j) (i j)
  price : ∀ j, Bit.Small (Bit.priceBits (N j)) (i j).price
  oracle : ∀ j, Oracle oracleTest (i j)

namespace PrizeInput
variable {N : ι → Nat} (h : PrizeInput src i N)
include h

theorem pull (ix : κ → ι) : PrizeInput (fun m => src (ix m)) (fun m => i (ix m)) (fun m => N (ix m)) :=
  ⟨h.cap.pull ix,fun m => h.graph (ix m),fun m => h.price (ix m),fun m => h.oracle (ix m)⟩

theorem steps (le : ∀ j, k j ≤ limit (i j).G.n) : Bound src k :=
  (h.cap.evaluate Bit.limit_poly).mono (fun j => Nat.le_trans (le j) (Bit.limit_le (h.graph j).vertices))

theorem memory (size : GraphSize src (fun j => (i j).G)) (le : ∀ j, k j ≤ limit (i j).G.n) :
    Foot src (fun j => stateData (i j).G.n (snapshot (i j) (k j))) := by
  let t j := snapshot (i j) (k j)
  let bands j := (t j).data.bands
  let rows j := (t j).data.rows
  let trace j := (t j).budget.trace
  let width j := Bit.ledgerBits (N j)
  have fit j := Bit.execution_fit (h.graph j) (h.price j) (h.oracle j) (le j)
  have old (j) := (Journal.atTime (h.oracle j) (k j)).1
  have ok j := (fit j).2.1.ok
  have cap : Bound src width := h.cap.evaluate Bit.ledger_poly
  have count := h.steps le
  have time : Bound src (fun j => (bands j).length) :=
    (h.cap.evaluate Bit.limit_poly).mono (fun j => (fit j).1)
  have band (j) (b : Band) (mem : b ∈ bands j) : BandLimit (width j) b := by
    obtain ⟨d,a⟩ := (fit j).2.2.2
    exact ⟨(a.bands b mem).1.small a.pos a.bound,
      fun v => ((a.bands b mem).2.2 v).small a.pos a.bound⟩
  have prior (j) (w : Support.Weight Row) (mem : w ∈ rows j) (v : Nat) :
      Bit.Small (width j) (w.item.prior v) := by
    obtain ⟨d,a⟩ := (fit j).2.2.2
    exact (a.prior w mem v).small a.pos a.bound
  have prot j := Bit.execution_probabilities (h.graph j) (h.price j) (h.oracle j) (le j)
  have prob := (h.cap.evaluate Bit.add_poly).mul count
  have ord := size.vertices
  have total := ord.add (Bound.const _ 1)
  have qlen : Bound src (fun j => (rows j).length) := total.mono (fun j => (ok j).size)
  have hist : Bound src (fun j => (trace j).length) :=
    (total.mul count).mono (fun j => (old j).trace)
  let ix (m : Slots rows) := m.1
  let iy (m : Slots bands) := m.1
  let iz (m : Slots trace) := m.1
  refine Foot.pair (Foot.pair (Foot.balance ord cap ?_)
      (Foot.dlist hist (Foot.pair (Foot.site (ord.pull iz) _) (Foot.price (Precision.of_small (cap.pull iz) ?_)))))
    (Foot.pair (Foot.pair (Foot.dlist time (Foot.band (ord.pull iy) (cap.pull iy)
      (fun m => band _ _ (item_mem bands m))))
      (Foot.dlist qlen (Foot.pair (Foot.rowData (ord.pull ix) (cap.pull ix) (time.pull ix)
        (fun m => band m.1) (fun m => prior _ _ (item_mem rows m))
        (fun m => (ok m.1).aligned _ (item_mem rows m)))
          (Foot.price (Precision.of_small (prob.pull ix) ?_))))) (Foot.journal size count old))
  · intro j v
    obtain ⟨_,a⟩ := (fit j).2.2.2
    exact (a.budget.funds v).small a.pos a.bound
  · intro m
    obtain ⟨_,a⟩ := (fit m.1).2.2.2
    exact (a.budget.trace _ (item_mem trace m)).small a.pos a.bound
  · intro m
    obtain ⟨_,pos,b,mass⟩ := prot m.1
    exact (mass _ (item_mem rows m)).small pos b

theorem current (input : Problem src x i) (le : ∀ j, k j ≤ limit (i j).G.n) :
    RoundRun src (fun j => .pair (x j) (stateData (i j).G.n (snapshot (i j) (k j)))) i
      (fun j => snapshot (i j) (k j)) := by
  have room := input.space.extend (h.memory input.graphRun.size le)
  have ok j := Journal.atTime (h.oracle j) (k j)
  obtain ⟨K,d,fit⟩ := Bit.metric_controls
  exact ⟨input.comp (Fast.id _ _).fst room,(Fast.id _ _).snd,h.oracle,
    fun j => (ok j).2.2,fun j => (ok j).2.1,N,
    fun j => Driver.envelope K d (N j),h.cap.evaluate ⟨K,d,fun _ => Nat.le_refl _⟩,
    fun j => fit _ _ (h.graph j) (h.price j) (h.oracle j) _ (le j)⟩

end PrizeInput
end KMST.RAM
