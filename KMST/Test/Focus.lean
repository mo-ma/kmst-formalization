import KMST.Test.Attached

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Extract a tree with a prescribed first attachment. A strictly
decreased distance always has distinct endpoints. -/
namespace KMST.Test
open Growth

def fallen (H : Graph) (e : Edge) := decide (e.weight < Metric.distance H e.u e.v)
def Starts (t : Tree) (e : Edge) := ∃ fs, t.edges = fs ++ [e]
def Marked (H : Graph) (t : Tree) := ∃ e, Starts t e ∧ fallen H e = true

def focus (r : Nat) (es : List Edge) : Option Edge → Tree
  | none => connect r es
  | some e => connect e.u (e :: es.erase e)

def Reach (r : Nat) (es : List Edge) (e : Edge) :=
  e ∈ es ∧ ∀ S, PrizeFlow.Flat es S → S e.u = S r

variable {G H : Graph} {r : Nat} {e : Edge} {es : List Edge} {vs : List Nat}
  {t : Tree} {o : Option Edge}

theorem Starts.mem (h : Starts t e) : e ∈ t.edges := by
  obtain ⟨fs,eq⟩ := h;rw [eq];simp

theorem Starts.last (h : Starts t e) : t.edges.getLast? = some e := by
  obtain ⟨fs,eq⟩ := h;rw [eq];simp

theorem start_last (h : t.edges.getLast? = some e) : Starts t e := by
  obtain ⟨fs,eq⟩ := List.getLast?_eq_some_iff.mp h
  exact ⟨_,eq⟩

theorem extend_start (n : Nat) (es : List Edge) (h : Starts t e) :
    Starts (Metric.extendTree n es t) e := by
  induction n generalizing es t with
  | zero => exact h
  | succ n ih =>
    rw [Metric.extendTree]
    cases es.find? (Metric.crosses t.vertices) with
    | none => exact h
    | some a =>
      obtain ⟨fs,eq⟩ := h
      exact ih _ ⟨Metric.orient t.vertices a :: fs,congrArg (List.cons _) eq⟩

theorem focus_start (r : Nat) (es : List Edge) (ne : e.u ≠ e.v) :
    Starts (focus r es (some e)) e := by
  have cut : Metric.crosses [e.u] e = true := by simp [Metric.crosses,Ne.symm ne]
  rw [focus,connect,List.length_cons,Metric.extendTree,List.find?_cons]
  simp only [cut]
  apply extend_start
  exact ⟨[],by simp [Metric.orient]⟩

theorem focus_spec (hr : r < G.n) (input : es ⊆ G.oriented)
    (span : Metric.Spans [r] es vs) (conn : Connected H) (size : H.n = G.n)
    (sel : ∀ e, o = some e → Reach r es e ∧ fallen H e = true) :
    Joins G vs (focus r es o) ∧ (focus r es o).cost ≤ total Edge.weight es ∧
    (o ≠ none → Marked H (focus r es o)) := by
  cases o with
  | none =>
    obtain ⟨b,sub,price⟩ := connect_spec hr input span
    exact ⟨⟨b,sub⟩,price,fun bad => False.elim (bad rfl)⟩
  | some a =>
    obtain ⟨⟨ha,reach⟩,smaller⟩ := sel a rfl
    have perm := List.perm_cons_erase ha
    have src := (Graph.oriented_bounds (input ha)).1
    have ne : a.u ≠ a.v := by
      intro eq
      have lt := of_decide_eq_true smaller
      have h : a.u < H.n := by rw [size];exact src
      rw [← eq,same_distance conn h] at lt
      have := a.nonneg
      grind
    have reachAll : Metric.Spans [a.u] (a :: es.erase a) vs := by
      intro S root closed
      have original : PrizeFlow.Flat es S := fun _ h => closed _ (perm.subset h)
      have rt := (reach S original).symm.trans (root _ List.mem_cons_self)
      exact span S (by simp [rt]) original
    obtain ⟨b,sub,price⟩ := connect_spec src (List.Subset.trans perm.symm.subset input) reachAll
    rw [total_perm Edge.weight perm]
    exact ⟨⟨b,sub⟩,price,fun _ => ⟨a,focus_start _ _ ne,smaller⟩⟩

end KMST.Test
