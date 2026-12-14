import KMST.Boost.Injection
import KMST.PrizeFlow.Expand
import KMST.Test.Compress

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable {X : List Nat} {a b c : Nat → Nat} {u v w : Nat}
    {S R : State} {i : Input}

variable [f : Funding] {p : Nat} {P : Tree} {ev : Alarm} {t : Tree}

theorem inject_mass (hist : ∀ z ∈ (run i).phases, Compatible P.vertices z.label a)
    (root : i.root ∈ P.vertices) :
    mass (run i).trace (reserved i (points i a)) ≤ mass (run i).trace (newLive i P) := by
  let L := reserved i (points i a)
  let R := newLive i P
  have loop (n : Nat) (s : State) (ok : Invariant i s) (fin : iterate i n s = run i)
      (le : mass s.trace L ≤ mass s.trace R) :
      mass (run i).trace L ≤ mass (run i).trace R := by
    induction n generalizing s with
    | zero => rw [← fin]; exact le
    | succ n ih =>
      rw [iterate] at fin
      cases ev : next i s with
      | none => rw [ev] at fin;rw [← fin];exact le
      | some b =>
        rw [ev] at fin
        have hp : current i s b ∈ (run i).phases := by
          rw [← fin]
          exact phases_mono i n (step i s b) List.mem_cons_self
        apply ih _ (ok.stepInv ev) fin
        simp only [step,mass_extend]
        have dt := (event_spec ok.dual ev).2.1
        by_cases zero : b.time = 0
        · rw [zero];grind
        have rateLe : rate (batch i s) L ≤ rate (batch i s) R :=
          inject_rate hp (by grind) (hist _ hp) root
        have := Rat.mul_le_mul_of_nonneg_left rateLe dt
        grind
  exact loop _ initial (inv_start i) rfl Rat.le_refl

theorem linked {keep : List Edge} (h : Anchors P.vertices (run i) a) (conn : Connected i.G)
    (built : Builds i.G P.vertices P.edges) (root : i.root ∈ P.vertices)
    (span : Connects i.root (fun w => w ∈ points i a) keep) :
    Metric.Spans [i.root] (keep ++ paths i a P.vertices) (liveSet i) := by
  intro q q0 closed w hw
  have hp := h.image conn root (alive_iff.mp hw).1
  have tree := h.trim conn hp (built.valid _ hp)
  have eq := span q (fun e he => closed _ (List.mem_append_left _ he))
    (a w) (List.mem_map.mpr ⟨_,hw,rfl⟩)
  have inc : w ∈ protect i a (a w) :=
    List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hw,by simp [fiber]⟩)
  have path := tree.tree.joined q (fun e he => closed _ (List.mem_append_right _
    (List.mem_flatMap.mpr ⟨_,hp,he⟩))) w (tree.keep inc) _ (tree.keep List.mem_cons_self)
  exact path.trans (eq.trans (q0 _ List.mem_cons_self))

omit f in
theorem connector {es : List Edge} (i : Input) (X : List Nat)
    (inside : es ⊆ i.G.oriented) (reach : Metric.Spans [i.root] es X) :
    let t := KMST.Test.connect i.root es
    Builds i.G t.vertices t.edges ∧ X ⊆ t.vertices ∧ t.cost ≤ total Edge.weight es := by
  obtain ⟨b,inc,le⟩ := PrizeFlow.finish_tree es.length ⟨[i.root],[]⟩
    (Builds.start i.validRoot) inside reach (Nat.le_refl _)
  exact ⟨b,inc,by simpa only [Tree.cost,total,Rat.zero_add] using le⟩

theorem comparison (conn : Connected i.G) (built : Builds i.G P.vertices P.edges)
    (fixed : i.fixed ⊆ P.vertices) :
    ∃ (D : Rat) (J : Tree), 0 ≤ D ∧ Builds i.G J.vertices J.edges ∧ liveSet i ⊆ J.vertices ∧
      J.cost ≤ P.cost - D + 2*debt i P.vertices ∧
      ∀ ys, liveSet i ⊆ ys → debt i ys ≤ debt i P.vertices + surplus i P + D := by
  obtain ⟨a,h,hist⟩ := final_anchors i P.vertices
  have root := fixed List.mem_cons_self
  have span : Connects i.root (fun w => w ∈ points i a) P.edges := by
    intro q closed w hw
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact built.same_side closed _ (h.image conn root (alive_iff.mp hv).1) _ root
  obtain ⟨keep,drop,perm,minimal⟩ := thin span
  have sub : keep ⊆ i.G.oriented :=
    fun _ he => built.in_graph (perm.symm.subset (List.mem_append_left _ he))
  obtain ⟨tree,inc,cost⟩ := connector i _ (List.append_subset.mpr
    ⟨sub,paths_inside h conn built⟩) (linked h conn built root minimal.1)
  refine ⟨total Edge.weight drop,_,total_nonneg (fun e _ => e.nonneg),tree,inc,?_,
    fun ys cover => debt_bound built fixed perm minimal cover (inject_mass hist root)⟩
  have eq : P.cost = total Edge.weight keep + total Edge.weight drop :=
    (total_perm _ perm).trans (total_append _ _ _)
  rw [total_append] at cost
  have := paths_cost h conn built fixed hist
  grind

end KMST.Boost.Predicted
