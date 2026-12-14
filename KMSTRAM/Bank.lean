import KMSTRAM.MetricRun

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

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

def cash (n : Nat) (s : Cash) := Data.pair (RAM.labels n s.color) (heights n s.funds)
def bandData (n : Nat) (b : Band) := Data.pair (fraction b.width) (cash n b.part)
def frameData (n : Nat) (f : PrizeFlow.Frame) := Data.pair (bandData n f.band) (row Data.atom f.reps)
def rowData (n : Nat) (r : Row) :=
  Data.pair (row (frameData n) r.frames) (.pair (row Data.atom r.reps) (heights n r.prior))
def weighted {α : Type} (enc : α → Data) (w : Support.Weight α) :=
  Data.pair (enc w.item) (fraction w.mass)
def offerData (o : Offer) := Data.pair (groupData o.endpoints) (.pair (tree o.path) (fraction o.drop))
def dealData (o : Offer) := Data.pair (groupData o.endpoints) (tree o.path)
def bookData (n : Nat) (a : Budget) := Data.pair (cash n a.cash) (row (payment n) a.trace)
def popData (n : Nat) (p : Population) :=
  Data.pair (.pair (row (bandData n) p.bands) (row (weighted (rowData n)) p.rows))
    (.pair (row edge p.edges) (row dealData p.deals))
def stateData (n : Nat) (s : PrizeFlow.State Population) :=
  Data.pair (bookData n s.budget) (popData n s.data)

theorem Problem.each {α : Type} {l : ι → List α} {enc : ι → α → Data} (h : Problem src x i)
    (list : Fast src x (fun j => row (enc j) (l j))) :
    Problem (fun m : Slots l => src m.1) (fun m => .pair (x m.1) (enc m.1 (item l m)))
      (fun m => i m.1) :=
  (h.pull (fun m : Slots l => m.1)).comp (Fast.id _ _).fst (list.dslots h.space)

theorem Problem.node (h : Problem src x i) :
    Fast src x (fun j => .atom (i j).root) := h.data.snd.fst

structure Bank (src : ι → List Nat) (x : ι → Data) (i : ι → Input) (s : ι → Cash) : Prop
    extends Problem src x i where
  money : Fast src x (fun j => cash (i j).G.n (s j))

namespace Bank
variable (h : Bank src x i s)
include h

theorem reindex (ix : κ → ι) {arg : κ → Data}
    (prev : Fast (fun j => src (ix j)) arg (fun j => x (ix j))) (space : Space (fun j => src (ix j)) arg) :
    Bank (fun j => src (ix j)) arg (fun j => i (ix j)) (fun j => s (ix j)) :=
  ⟨(h.toProblem.pull ix).comp prev space,prev.comp (h.money.pull ix)⟩

theorem slots {α : Type} {l : ι → List α} {enc : ι → α → Data}
    (list : Fast src x (fun j => row (enc j) (l j))) :
    Bank (fun m : Slots l => src m.1) (fun m => .pair (x m.1) (enc m.1 (item l m)))
      (fun m => i m.1) (fun m => s m.1) :=
  h.reindex (fun m : Slots l => m.1) (Fast.id _ _).fst (list.dslots h.space)

theorem color (key : Fast src x (fun j => .atom (v j))) (valid : ∀ j, v j ∈ (i j).vertices) :
    Fast src x (fun j => .atom ((s j).color (v j))) :=
  h.money.fst.labelAt h.order key (fun j => List.mem_range.mp (valid j))

theorem funds (key : Fast src x (fun j => .atom (v j))) (valid : ∀ j, v j ∈ (i j).vertices) :
    Fraction src x (fun j => (s j).funds (v j)) :=
  (h.money.snd.heightAt h.order key (fun j => List.mem_range.mp (valid j))).price h.space

theorem paying : Fast src x (fun j => row Data.atom (PrizeFlow.paying (i j) (s j))) := by
  have val := (h.slots h.vertices).funds (Fast.id _ _).snd (item_mem _)
  refine h.vertices.dfilter h.space (fun j v => decide (0 < (s j).funds v)) ?_
  exact (Decides.price (Fraction.const _ _ 0) val).congr (by simp)

theorem team : Fast src x (fun j => row Data.atom (PrizeFlow.team (i j) (s j))) :=
  h.node.cons h.paying (h.paying.len h.space)

theorem spend (time : Fast src x (fun j => fraction (d j))) :
    Fast src x (fun j => cash (i j).G.n (PrizeFlow.spend (s j) (d j))) := by
  let ix (m : Slots (fun j => (i j).vertices)) := m.1
  have a := h.slots h.vertices
  have val := a.funds (Fast.id _ _).snd (item_mem _)
  let vs j := (i j).vertices
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have zero := Fraction.const (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m))) 0
  have diff := val.sub (((time.price h.space).pull ix).comp arg.fst)
  exact h.money.fst.pair (h.vertices.map (h.vertices.len h.space) fraction
    (fun j => (PrizeFlow.spend (s j) (d j)).funds)
    ((Decides.price zero val).select fraction diff.run zero.run))

end Bank
end KMST.RAM
