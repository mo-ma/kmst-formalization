import KMST.Boost.Map

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable {X : List Nat} {a b c : Nat → Nat} {u v w : Nat}
    {S R : State} {i : Input}

variable [f : Funding] {p : Nat} {P : Tree} {ev : Alarm} {t : Tree}

def fiber (a : Nat → Nat) (p : Nat) := fun v => a v == p

theorem Anchors.joined (h : Anchors X (run i) a) (hp : p ∈ X) (valid : p < i.G.n) :
    Joined (raw i) (fiber a p) := by
  apply joined_of_span valid (records_inside i) List.nodup_range
  intro q start closed v hv
  have eq : a v = p := eq_of_beq (List.mem_filter.mp hv).2
  let r w := if a w = p then q w else false
  have agree : ∀ e ∈ (run i).recorded, a e.u = a e.v → r e.u = r e.v := by
    intro e he same
    by_cases yes : a e.v = p
    · have mem : e ∈ (raw i).edges.filter (internal (fiber a p)) :=
        List.mem_filter.mpr ⟨he,by simp [internal,fiber,same,yes]⟩
      simp [r,same,yes,closed _ mem]
    · simp [r,same,yes]
  have z := h.paths r agree v
  simpa [r,eq,h.fixed p hp,start _ List.mem_cons_self] using z

def protect (i : Input) (a : Nat → Nat) (p : Nat) :=
  p :: (liveSet i).filter (fiber a p)

def limb (i : Input) (a : Nat → Nat) (p : Nat) :=
  (peel (inactive i) (protect i a p) i.G.n (restrict (raw i) (fiber a p))).1

abbrev Trimmed (i : Input) (a : Nat → Nat) (p : Nat) (t : Tree) :=
  Pruning i.G (inactive i) (protect i a p) (restrict (raw i) (fiber a p)) t

theorem Anchors.trim (h : Anchors X (run i) a) (conn : Connected i.G) (hp : p ∈ X)
    (valid : p < i.G.n) : Trimmed i a p (limb i a p) := by
  have sub : protect i a p ⊆ (restrict (raw i) (fiber a p)).vertices := by
    intro w hw
    rcases List.mem_cons.mp hw with rfl|mem
    · exact List.mem_filter.mpr ⟨List.mem_range.mpr valid,by simp [fiber,h.fixed _ hp]⟩
    obtain ⟨live,yes⟩ := List.mem_filter.mp mem
    exact List.mem_filter.mpr ⟨(alive_iff.mp live).1,yes⟩
  have pos : 0 < (raw i).vertices.countP (fiber a p) :=
    List.countP_pos_iff.mpr ⟨p,List.mem_range.mpr valid,by simp [fiber,h.fixed _ hp]⟩
  have joined := h.joined hp valid
  have bound := (raw_tree conn).sparse _ pos
  unfold Joined at joined
  have tree := (raw_tree conn).induced (S := fiber a p) (by omega)
  exact (peel_spec _ tree sub
    (Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range))
    (by simp [protect])).1

theorem limb_joined (conn : Connected i.G) (ok : Trimmed i a p t)
    (hp : current i S ev ∈ (run i).phases) (x : Nat) : Joined t (part S x) :=
  intersection (raw_tree conn) ok.tree (ok.vertices.trans List.filter_sublist)
    (ok.edges.trans List.filter_sublist) (phase_joined hp x)

theorem limb_twice (ok : Trimmed i a p t) {s : Site} (hs : s ∈ inactive i)
    (away : s.side p = false) (hw : w ∈ t.vertices) (hit : s.side w = true) :
    2 ≤ boundary s t.edges := by
  have safe : ∀ v ∈ protect i a p, s.side v = false := by
    intro v hv
    rcases List.mem_cons.mp hv with rfl|mem
    · exact away
    exact (alive_iff.mp (List.mem_filter.mp mem).1).2 s hs
  have ne : boundary s t.edges ≠ 1 := fun h => ok.done _ hs (removable_iff.mpr ⟨safe,h⟩)
  have pos : 0 < boundary s t.edges := by
    apply boundary_pos.mpr
    apply Classical.byContradiction
    intro no
    have eq := ok.tree.joined s.side (fun e he =>
      Classical.byContradiction (fun diff => no ⟨e,he,diff⟩)) w hw p (ok.keep List.mem_cons_self)
    rw [hit,away] at eq
    contradiction
  omega

end KMST.Boost.Predicted
