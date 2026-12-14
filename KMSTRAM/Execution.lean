import KMSTRAM.LedgerRun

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

section
variable [prices : PrizeScale]

theorem Problem.openRows (h : Problem src x i) :
    Fast src x (fun j => stateData (i j).G.n (PrizeFlow.initial (i j) policy)) := by
  have nil := Fast.nil src x Data.atom
  have cash := h.initialCash
  have zero := h.vertices.map (h.vertices.len h.space) fraction (fun _ _ => 0) (Fast.fixed _ _ _)
  have first : Fast src x (fun j => weighted (rowData (i j).G.n)
      ⟨⟨[],PrizeFlow.team (i j) (PrizeFlow.start (prize (i j))),fun _ => 0⟩,1⟩) :=
    (nil.pair (cash.team.pair zero)).pair (Fast.fixed _ _ (fraction 1))
  exact (cash.money.pair nil).pair ((nil.pair first.doneOne).pair (nil.pair nil))

theorem PrizeInput.execute {N : ι → Nat} (h : PrizeInput src i N) (input : Problem src x i) :
    Fast src x (fun j => stateData (i j).G.n (PrizeFlow.execute (i j) policy).1) := by
  let count j := limit (i j).G.n
  let ix (m : Steps count) := m.1
  have a := input.orderRun
  have num : Counter src x count := ((a.add a).mul (a.add (.const _ _ 1))).add a
  have current := (h.pull ix).current (input.pull ix) (k := fun m => m.2.val)
    (fun m => Nat.le_of_lt m.2.isLt)
  refine num.run.diterate num.bound (fun j => stateData (i j).G.n)
    (fun j => snapshot (i j)) input.openRows ?_
  exact current.step.congr (fun m => congrArg (stateData (i m.1).G.n)
    (Bit.loop_one_more (i m.1) oracleTest _ m.2.val).symm)

end
namespace Instance

theorem req_bits (j : Need) :
    Bit.Source (bits (reqSrc j)) (request j) ∧
    Bit.Small (Bit.priceBits (bits (reqSrc j))) (request j).price := by
  let u := j.val.val
  have mem : (price j.val,(key u).2) ∈ Driver.keys u.1.G.n (bits u.1.input) Driver.limit :=
    item_mem keyList u
  have reg : Metric.Region u.1.G (region u) := Metric.region _ _ _
  have got := Bit.purchase_input (k := u.1.k) (i := base j.val) u.1.conn mem reg rfl (purchase_case j)
  exact ⟨got.1,got.2.1⟩

theorem req_input : PrizeInput reqSrc request :=
  ⟨Bound.poly _ Bit.Poly.input,fun j => (req_bits j).1,fun j => (req_bits j).2,
    fun j => ⟨KMST.Test.metric_tests,req_conn j,req_complete j⟩⟩

theorem execution : Fast reqSrc reqEnv
    (fun j => stateData (request j).G.n (PrizeFlow.execute (request j) policy).1) :=
  req_input.execute job

end Instance
end KMST.RAM
