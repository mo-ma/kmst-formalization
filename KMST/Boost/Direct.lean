import KMST.Boost.Sweep

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

open Param Search

theorem Setup.atPoint (h : Setup i B k) (p : Form) (x : Rat) : Setup (point i p x) B k :=
  ⟨h.conn,h.complete,h.valid,h.short,h.quota,h.pos⟩

theorem Output.back {p : Form} {x : Rat} (h : Output (point i p x) B k t) :
    Output i B k t := ⟨h.tree,h.cost⟩

theorem Safe.atPoint (h : Safe i B ps) (p : Form) (x : Rat) : Safe (point i p x) B ps := by
  intro q hq
  obtain ⟨⟨s,m,c,f,d⟩,b⟩ := h q hq
  exact ⟨⟨s,m,c,f,d⟩,b⟩

theorem Setup.ordinary (h : Setup i B k) (low : First.value i k ≤ threshold B)
    (tree : Unordered i.G t) (keep : i.fixed ⊆ t.vertices) (num : t.vertices.length = k)
    (cost : SizeCost (First.value i k) (rho explicit B) t.cost) :
    Output i B k (orderTree t i.root) := by
  obtain ⟨out,eq,_⟩ := tree.order (keep List.mem_cons_self)
  rw [num] at out
  have bound := cost.bound h.rho_bound.1
  have := h.loss_nn
  exact ⟨out,by rw [eq];unfold cap;grind⟩

theorem Setup.purchased (h : Setup i B k) (safe : Safe i B ps) (paid : excess i k B ≤ gain i ps)
    (tree : Unordered (enabled i ps).G t) (keep : i.fixed ⊆ t.vertices) (num : t.vertices.length = k)
    (cost : SizeCost (First.value (enabled i ps) k) (rho explicit B) t.cost) :
    Output i B k (Purchase.restore i ps t k) := by
  have links : ∀ p ∈ ps, Linked i (rho explicit B) i.vertices p := fun _ hp => (safe _ hp).1
  have ctrl : Controlled i.G (enabled i ps).G ps := by
    have := control i ps [] 0
    rw [List.append_nil] at this;exact this
  obtain ⟨out,le⟩ := restore_spec links ctrl tree (keep List.mem_cons_self) h.quota
    (Nat.le_of_eq num.symm)
  have full : ∀ p ∈ ps++[], Linked i (rho explicit B) i.vertices p := by
    rw [List.append_nil];exact links
  have aug := Augment.lower_bound (network_ext h.complete h.valid full 0)
    h.conn (connected h.conn _ _ _) k
  change First.value (enabled i ps) k ≤ First.value i k-credit i ps at aug
  have bound := cost.bound h.rho_bound.1
  have := h.loss_nn
  rw [fee_eq] at le
  unfold excess gain at paid
  exact ⟨out,by unfold cap;grind⟩

namespace Sweep

variable {U z : Rat}

def answer (i : Input) (k : Nat) (U : Rat) (ps : List Parcel) (z : Rat) :
    Second.Action → Tree
  | .switch => single (point i (line i.price U) z) k ps
  | .direct b x y =>
    let p := line i.price U
    let j := Second.pick i (enabled i ps) b
    let t := Bridge.transition (point j p z) (point j p x) (point j p y) k
    if b then Purchase.restore (point i p z) ps t k else orderTree t i.root

set_option maxHeartbeats 600000 in
theorem answer_spec (h : Setup i B k) (safe : Safe i B ps) (owned : Owned i ps)
    {act : Second.Action} (ok : Correct i (enabled i ps) B U k z act)
    (pay : let u := point i (line i.price U) z
           threshold B ≤ First.value u k → excess u k B ≤ gain u ps) :
    Output i B k (answer i k U ps z act) := by
  let p := line i.price U
  let u := point i p z
  let j := enabled i ps
  have later := h.atPoint p z
  apply Output.back (p := p) (x := z)
  have safe' := safe.atPoint p z
  cases act with
  | switch =>
    obtain ⟨atT,gap⟩ := ok
    exact later.single safe' owned (by unfold excess p;grind) (pay (by grind)) gap
  | direct b x y =>
    obtain ⟨allowed,l,r,lo,hi⟩ := ok
    cases b with
    | false =>
      have sol := Bridge.transition_spec l r h.conn h.valid h.short lo hi
      exact later.ordinary (by simpa only [allows,Bool.false_eq_true,if_false] using allowed)
        sol.1 sol.2.1 sol.2.2.1 sol.2.2.2
    | true =>
      have conn : Connected j.G := connected h.conn _ _ _
      have sh : Short j (rho explicit B) := Purchase.short h.short _ _ _
      have sol := Bridge.transition_spec l r conn h.valid sh lo hi
      let t := Bridge.transition (point j p z) (point j p x) (point j p y) k
      have eq : enabled u ps = point j p z := rfl
      have cost : SizeCost (First.value (enabled u ps) k) (rho explicit B) t.cost := by
        rw [eq];exact sol.2.2.2
      exact later.purchased (t := t) safe' (pay (by simpa only [allows,if_true] using allowed))
        sol.1 sol.2.1 sol.2.2.1 cost

end Sweep
end KMST.Boost
