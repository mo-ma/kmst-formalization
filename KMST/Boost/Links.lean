import KMST.Boost.Stages

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

def threshold (B : Rat) := a*((1+η)*B)
def loss (B : Rat) := 2*KMST.h explicit B
def cap (B : Rat) := 2*(threshold B + 2*loss B)+2*rho explicit B

structure Setup (i : Input) (B : Rat) (k : Nat) : Prop where
  conn : Connected i.G
  complete : Purchase.Complete i.G
  valid : i.fixed ⊆ i.vertices
  short : Short i (rho explicit B)
  quota : 0 < k
  pos : 0 < B

def Safe (i : Input) (B : Rat) (ps : List Parcel) :=
  ∀ p ∈ ps, Linked i (rho explicit B) i.vertices p ∧ fee p ≤ loss B

structure Output (i : Input) (B : Rat) (k : Nat) (t : Tree) : Prop where
  tree : Feasible i.G k t
  cost : t.cost ≤ cap B

theorem cap_le (pos : 0 ≤ B) : cap B ≤ (1+η)*B*(2*halfLimit) := by
  have e : explicit.eta = η := rfl
  unfold cap threshold halfLimit loss rho KMST.h
  rw [e]
  unfold η
  grind

theorem Output.cost_bound {C : Rat} (ans : Output i B k t)
    (pos : 0 < B) (guess : B ≤ C) :
    100000*t.cost ≤ 193135*C :=
  normalize pos guess (Rat.le_trans ans.cost (cap_le (Rat.le_of_lt pos)))

theorem Setup.hpos (h : Setup i B k) : 0 < KMST.h explicit B :=
  Rat.mul_pos parameters_valid.etaLo h.pos

theorem Setup.rho_bound (h : Setup i B k) :
    0 ≤ rho explicit B ∧ rho explicit B ≤ KMST.h explicit B := by
  have nn := Rat.le_of_lt h.hpos
  have le := Rat.mul_le_mul_of_nonneg_right parameters_valid.small.2.2.2 nn
  rw [Rat.one_mul] at le
  exact ⟨Rat.le_of_lt (Rat.mul_pos parameters_valid.etaLo h.hpos),le⟩

theorem Setup.safe (h : Setup i B k) (tree : Builds i.G t.vertices t.edges) :
    Safe i B (pieces i B t) := by
  obtain ⟨links,_,split,_⟩ := packages_spec tree h.short h.hpos
  intro p hp
  have link := links p hp
  obtain ⟨⟨ctr,inside,input,reach⟩,mem,center,fixed,short⟩ := link
  have price := split.moving (x := p.quote i) (List.mem_map_of_mem hp)
  change p.part.cost + p.link.weight ≤ _ at price
  have := h.rho_bound.2
  exact ⟨⟨⟨ctr,fun _ hv => List.mem_range.mpr (tree.valid _ (inside hv)),input,reach⟩,
      mem,center,fixed,short⟩,by unfold fee loss;grind⟩

theorem Safe.sub (h : Safe i B ps) (sub : ds ⊆ ps) : Safe i B ds :=
  fun p hp => h p (sub hp)

theorem Safe.perm (h : Safe i B ps) (perm : ds.Perm ps) : Safe i B ds :=
  h.sub (fun _ h => perm.mem_iff.mp h)

theorem Safe.append (h : Safe i B ps) (g : Safe i B ds) : Safe i B (ps++ds) :=
  fun _ hp => (List.mem_append.mp hp).elim (h _) (g _)

theorem Setup.restore (h : Setup i B k) (safe : Safe i B (ps++[p]))
    (pay : First.value i k - threshold B - loss B ≤ gain i ps)
    (cross : Second.crossing i k ps p) :
    Output i B k (Purchase.restore i (ps++[p]) (Moving.solve i ps p k) k) := by
  obtain ⟨v,tree,keep,num,cost⟩ := Moving.moves i B k ps p h.conn h.valid h.short cross
  have links : ∀ x ∈ ps++[p], Linked i (rho explicit B) i.vertices x :=
    fun _ hx => (safe _ hx).1
  obtain ⟨out,le⟩ := restore_spec links (control i ps [p] v) tree (keep List.mem_cons_self)
    h.quota (Nat.le_of_eq num.symm)
  have paid := Augment.lower_bound (network_ext h.complete h.valid links v)
    h.conn (connected h.conn ps [p] v) k
  change First.value (network i ps [p] v) k ≤ First.value i k-credit i ps at paid
  have hi := cost.bound h.rho_bound.1
  have piece := (safe p (List.mem_append_right ps List.mem_cons_self)).2
  rw [fee_eq,total_append,total,total] at le
  unfold gain at pay
  exact ⟨out,by unfold cap;grind⟩

end KMST.Boost
