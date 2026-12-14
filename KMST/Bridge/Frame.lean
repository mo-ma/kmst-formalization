import KMST.Bridge.Layers

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Convert the insertion invariants into exactly the hypotheses needed
for degree and payment accounting. The sole extra requirement is r.
If there is none, use the root for r. -/
namespace KMST.Bridge
open Growth Closure

structure Context (i : Input) (p : Gap) (r : Nat) : Prop where
  valid : p.Valid i.G
  full : p.F.vertices = i.vertices
  tight : ∀ e ∈ p.F.edges, mass (run i).trace (crosses e) = e.weight
  fixed : i.fixed ⊆ p.Z
  extra : p.Z ⊆ r :: i.fixed
  saved : r ∈ p.Z
  activeNodes : active i ⊆ p.H
  paid : ∀ c ∈ p.D, Funded i c

structure Frame (i : Input) (D : List Site) (t : Tree) (r v : Nat) : Prop where
  tree : Unordered i.G t
  tight : ∀ e ∈ t.edges, mass (run i).trace (crosses e) = e.weight
  fixed : i.fixed ⊆ t.vertices
  first : r ∈ t.vertices
  last : v ∈ t.vertices
  fam : Family t D
  joined : ∀ c ∈ active i, Joined t c.side
  paid : ∀ d ∈ D, Funded i d
  omitted : ∀ w ∈ i.vertices, w ∉ t.vertices → mass (run i).trace (owner i w) = i.price
  leaf : ∀ d ∈ D, boundary d t.edges = 1 → d.side r = true ∨ d.side v = true
  conflict : ∀ c ∈ active i, Hits c t.vertices → c.owner ∉ t.vertices → c.side v = true

variable {i : Input} {p : Gap} {r v k : Nat} {xs : List Nat}

theorem preserves (p : Gap) (k : Nat) : p.small.vertices ⊆ (p.fill k).1 := by
  have loop (n u : Nat) (ws : List Nat) : ws ⊆ (p.insertN n ws u).1 := by
    induction n generalizing u ws with
    | zero => exact List.Subset.refl _
    | succ n ih =>
      rw [Gap.insertN]
      exact List.Subset.trans (by simp : ws ⊆ p.advance ws :: ws) (ih _ _)
  exact loop _ _ _

theorem Context.frame (h : Context i p r) (cur : p.Current xs v) (sub : p.small.vertices ⊆ xs) :
    Frame i p.D (p.part xs) r v := by
  have tree := cur.tree h.valid
  have small : xs ⊆ (p.part xs).vertices := fun _ hw => cur.inPart h.valid hw
  have back : (p.part xs).vertices ⊆ xs :=
    fun _ hw => mark_mem.mp (List.mem_filter.mp hw).2
  have site {c : Site} (hc : c ∈ p.H) : Joined (p.part xs) c.side :=
    intersection h.valid.tree tree List.filter_sublist List.filter_sublist (h.valid.fam.2 _ hc)
  have fixed := List.Subset.trans h.fixed cur.keep
  have bound : xs ⊆ i.vertices := h.full ▸ cur.sub h.valid
  refine ⟨tree,fun e he => h.tight e (List.mem_filter.mp he).1,
    List.Subset.trans fixed small,small (cur.keep h.saved),small cur.lastMem,
    ⟨h.valid.permissions.1,fun _ hd => site (h.valid.sub hd)⟩,
    fun _ hc => site (h.activeNodes hc),h.paid,?_,?_,?_⟩
  · intro w hw miss
    have valid : w ∈ p.F.vertices := by rw [h.full];exact hw
    obtain ⟨d,hd,hit,_⟩ := h.valid.left.omitted w valid (fun mem => miss (small (sub mem)))
    exact (h.paid d hd w hw hit).2.1
  · intro d hd one
    by_cases hit : d.side r = true
    · exact Or.inl hit
    have avoids : Avoids d p.Z := by
      intro w hw
      rcases List.mem_cons.mp (h.extra hw) with rfl|mem
      · exact Bool.eq_false_iff.mpr hit
      · exact Bool.eq_false_iff.mpr
          (fun yes => (h.paid _ hd w (bound (cur.keep hw)) yes).1 mem)
    exact Or.inr (cur.leaves d hd ⟨avoids,one⟩).1
  · rintro c hc ⟨w,hw,hit⟩ no
    have valid : c.owner ∈ i.vertices := by
      obtain ⟨d,mem,_⟩ := positive_iff.mp hc
      exact (run_spec i).1.dual.index _ mem
    have exp : p.Exposed xs c.owner := by
      refine ⟨by rw [h.full];exact valid,fun mem => no (small mem),?_⟩
      intro d hd yes
      exact ⟨_,back hw,(h.paid _ hd _ valid yes).2.2 c hc rfl _ (bound (back hw)) hit⟩
    exact cur.conflicts c (h.activeNodes hc) ⟨⟨_,back hw,hit⟩,_,exp,c.own⟩

theorem Context.filled (h : Context i p r) (lo : p.small.vertices.length ≤ k)
    (hi : k ≤ p.large.vertices.length) :
    Frame i p.D (p.output k) r (p.fill k).2 ∧ (p.output k).vertices.length = k := by
  obtain ⟨cur,_,_,size⟩ := Gap.fill_spec h.valid lo hi
  exact ⟨h.frame cur (preserves p k),size⟩

end KMST.Bridge
