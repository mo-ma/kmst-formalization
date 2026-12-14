import KMST.Moving.Payment

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Reprice every recorded arc at the limiting parameter. Pruning uses
only the ordered endpoint pairs, so its vertex list is unchanged. -/
namespace KMST.Moving
open Growth Search Param Flow Closure Bridge

def ends (e : Edge) := (e.u,e.v)
def Shape (t u : Tree) := t.vertices = u.vertices ∧ t.edges.map ends = u.edges.map ends
def tree (g : Segment) (x z : Rat) : Tree := ⟨g.input.vertices,(history g x z).recorded⟩

variable {g : Segment} {x z : Rat} {t u : Tree}

theorem Shape.count (same : Shape t u) (f : Nat → Nat → Bool) :
    t.edges.countP (fun e => f e.u e.v) = u.edges.countP (fun e => f e.u e.v) := by
  have eq := congrArg (List.countP (fun p : Nat × Nat => f p.1 p.2)) same.2
  rw [List.countP_map,List.countP_map] at eq
  exact eq

theorem Shape.restricted (same : Shape t u) (p : Mask) :
    Shape (restrict t p) (restrict u p) := by
  refine ⟨congrArg (List.filter p) same.1,?_⟩
  have eq := congrArg (List.filter (fun a : Nat × Nat => p a.1 && p a.2)) same.2
  rw [List.filter_map,List.filter_map] at eq
  exact eq

theorem Shape.closed (same : Shape t u) (cs : List Site) (Z : List Nat) :
    (close t cs Z).vertices = (close u cs Z).vertices := by
  have aux (n : Nat) (a b : Tree) (s : Shape a b) :
      (peel cs Z n a).1.vertices = (peel cs Z n b).1.vertices := by
    induction n generalizing a b with
    | zero => exact s.1
    | succ n ih =>
      have eq : removable Z a = removable Z b := by
        funext c
        have sameB : boundary c a.edges = boundary c b.edges :=
          s.count (fun v w => decide (c.side v ≠ c.side w))
        rw [removable,removable,sameB]
      rw [peel,peel,eq]
      cases cs.find? (removable Z b) with
      | none => exact s.1
      | some c => exact ih _ _ (s.restricted _)
  rw [close,close,same.1]
  exact aux _ _ _ same

theorem Limit.shape (lim : Limit g x z) : Shape (tree g x z) (raw (g.atFee x)) := by
  refine ⟨rfl,?_⟩
  rw [tree,raw,← sample g lim.1]
  simp only [history,Draft.eval,List.map_map]
  rfl

theorem Limit.tree_spec (lim : Limit g x z) (conn : Connected g.input.G) :
    Unordered (g.atFee z).G (tree g x z) := by
  have orig := raw_tree (i := g.atFee x) (Purchase.connected conn _ _ _)
  have ok := (lim.path conn).1.2.2.1
  refine ⟨orig.distinct,orig.valid,?_,?_,?_,?_⟩
  · exact fun _ he => List.mem_append_left _ (ok.tight _ he).1
  · intro e he
    obtain ⟨hu,hv⟩ := (g.atFee z).G.endpoints e (ok.tight _ he).1
    exact ⟨List.mem_range.mpr hu,List.mem_range.mpr hv⟩
  · intro S pos
    have eq : (tree g x z).edges.countP (internal S) =
        (raw (g.atFee x)).edges.countP (internal S) :=
      lim.shape.count (fun v w => S v && S w)
    rw [eq];exact orig.sparse S pos
  · have eq := congrArg List.length lim.shape.2
    simp only [List.length_map] at eq
    rw [eq];exact orig.count

theorem common_family (lim : Limit g x z) (conn : Connected g.input.G) :
    Family (tree g x z) (family (g.atFee z) (g.atFee x)) := by
  have fam := family_of_history (i := g.atFee z) (j := g.atFee x)
    (Purchase.connected conn _ _ _) (fun _ hc => lim.historical conn hc)
  refine ⟨fam.1,?_⟩
  intro c hc
  have eq : (tree g x z).edges.countP (internal c.side) =
      (raw (g.atFee x)).edges.countP (internal c.side) :=
    lim.shape.count (fun v w => c.side v && c.side w)
  rw [Joined,eq];exact fam.2 _ hc

theorem sampleBase (lim : Limit g x z) (conn : Connected g.input.G)
    (valid : g.input.fixed ⊆ g.input.vertices) :
    Base (g.atFee z) (tree g x z) (family (g.atFee z) (g.atFee x)) := by
  refine ⟨lim.tree_spec conn,rfl,valid,?_,common_family lim conn,
    List.mem_append_left _ List.mem_cons_self,fun _ h => List.mem_append_left _ (active_core _ h)⟩
  intro e he
  rw [← lim.equal conn]
  exact ((lim.path conn).1.2.2.1.tight e he).2.2

end KMST.Moving
