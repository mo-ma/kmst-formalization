import KMST.Purchase.Network

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! An off shortcut duplicates the corresponding ordinary edge. The
scheduler always takes the first occurrence on a tie, so adding a full
second copy cannot change even the recorded history. -/
namespace KMST.Purchase
open Growth

def earlier : Option Alarm → Option Alarm → Option Alarm
  | none,b => b
  | a,none => a
  | some a,some b => if a.time ≤ b.time then some a else some b

theorem earlier_assoc (a b c : Option Alarm) :
    earlier (earlier a b) c = earlier a (earlier b c) := by
  cases a <;> cases b <;> cases c <;> simp [earlier]
  all_goals grind

theorem earliest_append (xs ys : List Alarm) :
    earliest (xs ++ ys) = earlier (earliest xs) (earliest ys) := by
  have cons (x : Alarm) (zs : List Alarm) : earliest (x::zs) = earlier (some x) (earliest zs) := by
    rw [earliest];cases earliest zs <;> rfl
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.cons_append,cons,cons,ih,earlier_assoc]

theorem repeat_edges (xs ys : List Alarm) :
    earliest (xs ++ xs ++ ys) = earliest (xs ++ ys) := by
  rw [earliest_append,earliest_append,earliest_append]
  have eq : earlier (earliest xs) (earliest xs) = earliest xs := by
    cases earliest xs <;> simp [earlier]
  rw [eq]

theorem off_edges (i : Input) : (enabled i []).G.edges = i.G.edges ++ i.G.edges := by
  have same : alter [] [] 0 = id := by
    funext e
    simp [alter,amount,Supports,e.nonneg]
  change i.G.edges ++ i.G.edges.map (alter [] [] 0) = _
  rw [same,List.map_id]

theorem off_next (i : Input) (s : State) : next (enabled i []) s = next i s := by
  have keep : live (enabled i []) s.trace s.color = live i s.trace s.color := by
    funext a;cases a <;> rfl
  have alarmEq : alarm (enabled i []) s.trace (batch (enabled i []) s) =
      alarm i s.trace (batch i s) := by
    funext a;cases a <;> rfl
  have vs : (enabled i []).vertices = i.vertices := rfl
  simp only [next,schedule,pending,Input.resources,keep,alarmEq,off_edges,vs,List.map_append,
    List.filter_append,List.filterMap_append]
  exact repeat_edges _ _

theorem off_run (i : Input) : run (enabled i []) = run i := by
  have loop (n : Nat) (s : State) : iterate (enabled i []) n s = iterate i n s := by
    induction n generalizing s with
    | zero => rfl
    | succ n ih =>
      rw [iterate,iterate,off_next]
      cases next i s with
      | none => rfl
      | some b => exact ih (step i s b)
  exact loop _ _

theorem off_pruned (i : Input) : pruned (enabled i []) = pruned i := by
  simp only [pruned,prune,raw,inactive,off_run]
  rfl

theorem off_lower (i : Input) (k : Nat) :
    Growth.lower (enabled i []) (run (enabled i [])).trace k = Growth.lower i (run i).trace k := by
  rw [off_run];rfl

end KMST.Purchase
