import KMSTRAM.Boost.Candidate

namespace KMST.RAM.Instance
open Driver
set_option autoImplicit false
local instance : Tuning := numerical

/-- Only the answer field is used by the list and reconstruction compiler.
The runtime proof uses the actual program, independently of plan costs. -/
def premiumPlan (repair : Boost.Repair) (i : Instance) : Plan :=
  ⟨0,fun a =>
    let R := regionOf i.G a
    let H := Metric.closure i.G R
    let v := Metric.code R (a.2.headD 0)
    let out := if h : 0 < a.2.length ∧ v < H.n then
        let u := First.base H v (a.2.tail.map (Metric.code R)) h.2
        some (Boost.candidate premium (Boost.predict repair) u a.1 i.k).1
      else none
    ⟨out,false,0⟩⟩

theorem reconstruct_eq (repair : Boost.Repair) (i : Instance) (a : Key) :
    (premiumPlan repair i).reconstruct i.G i.k a =
      (Boost.handle premium (Boost.predict repair) i.G i.k a).1 := by
  obtain ⟨B,_|⟨r,A⟩⟩ := a
  · simp [Plan.reconstruct,premiumPlan,Boost.handle]
  · simp only [Plan.reconstruct,premiumPlan,Boost.handle,List.length_cons,
      List.headD_cons,List.tail_cons,Nat.zero_lt_succ,true_and]
    split <;> rfl

end KMST.RAM.Instance
