import KMST.PrizeFlow.Evolve

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

/-! Interface to the changed-label metric test. Put the root, or a
largest labeled endpoint when the root is absent, in the seed slot.
The remaining endpoints give exactly the available weight W. -/
namespace KMST.PrizeFlow
open Growth Support

structure Connection where
  ends : Set
  path : Tree

abbrev Labels := Nat → Rat
abbrev Test := Input → Labels → Labels → Option Connection

def Prior (test : Test) (i : Input) (h : Labels) :=
  h = (fun _ => 0) ∨ ∃ old, test i old h = none

def Labeling (i : Input) (h : Labels) :=
  h i.root = 0 ∧ ∀ v ∈ i.vertices, 0 ≤ h v

structure Positive (i : Input) (old h : Labels) (c : Connection) : Prop where
  valid : c.ends.valid i
  distinct : c.ends.nodes.Nodup
  many : c.ends.rest ≠ []
  positive : ∀ u ∈ c.ends.rest, 0 < h u
  greatest : c.ends.seed = i.root ∨ ∀ u ∈ c.ends.rest, h u ≤ h c.ends.seed
  tree : Builds i.G c.path.vertices c.path.edges
  cover : c.ends.nodes ⊆ c.path.vertices
  cheap : c.path.cost ≤ explicit.alpha * total h c.ends.rest
  changed : ∃ v ∈ c.ends.nodes, 0 < h v ∧ old v ≠ h v

def Negative (i : Input) (h : Labels) :=
  ∀ O : Tree, Builds i.G O.vertices O.edges → i.root ∈ O.vertices →
    explicit.gamma * total h O.vertices ≤ O.cost

def Tests (test : Test) :=
  ∀ (i : Input), Connected i.G → Purchase.Complete i.G →
    ∀ old h, Labeling i old → Labeling i h → Prior test i old →
    match test i old h with
    | some c => Positive i old h c
    | none => Negative i h

def Always (i : Input) (bs : List Band) (v : Nat) :=
  ∀ x ∈ bs, x.part.color v ∈ team i x.part

structure Prepared (test : Test) (i : Input) (bs : List Band) (r : Row) : Prop where
  prior : Prior test i r.prior
  old : Labeling i r.prior
  changed : ∀ v ∈ i.vertices, 0 < r.labels v → r.prior v ≠ r.labels v → Always i bs v

variable {i : Input} {s shadow : Cash} {bs : List Band} {r : Row} {E : Set}
  {v u : Nat} {x y : Frame} {c : Connection} {test : Test}

theorem Aligned.labeling (al : Aligned i s bs r) (ch : Chain i s shadow bs) :
    Labeling i r.labels := by
  refine ⟨if_pos al.now.root,?_⟩
  intro v _
  rw [Row.labels]
  split
  · exact Rat.le_refl
  apply total_nonneg
  intro x hx
  split
  · exact Rat.le_of_lt (ch.pos _ (al.mem hx))
  · exact Rat.le_refl

theorem Aligned.always (al : Aligned i s bs r) (h : v ∈ r.reps) : Always i bs v := by
  intro a ha
  rw [← al.bands] at ha
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  exact (al.past _ hx).active.mpr ⟨_,al.persist _ hx h,rfl⟩

theorem joined_of_changed (al : Aligned i s bs r) (ready : Prepared test i bs r)
    (yes : Positive i r.prior r.labels c) : PrizeFlow.Joined i bs c.ends := by
  obtain ⟨v,hv,pos,ne⟩ := yes.changed
  intro b hb
  have active := ready.changed v (yes.valid hv) pos ne b hb
  have hit : PrizeFlow.hit b.part c.ends (b.part.color v) = true := by
    rw [← al.bands] at hb
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
    rw [(al.past _ hx).reg.hit_color]
    exact endpoint _ hv
  exact List.length_pos_of_mem (List.mem_filter.mpr ⟨active,hit⟩)

theorem Aligned.nested (al : Aligned i s bs r) (hx : x ∈ r.frames)
    (hy : y ∈ r.frames) : x.reps ⊆ y.reps ∨ y.reps ⊆ x.reps := by
  have aux (fs : List Frame) (o : fs.Pairwise (fun a b => b.reps ⊆ a.reps))
      (mx : x ∈ fs) (my : y ∈ fs) : x.reps ⊆ y.reps ∨ y.reps ⊆ x.reps := by
    induction fs with
    | nil => contradiction
    | cons a fs ih =>
      obtain ⟨first,tail⟩ := List.pairwise_cons.mp o
      rcases List.mem_cons.mp mx with rfl|px <;> rcases List.mem_cons.mp my with rfl|py
      · exact Or.inl (List.Subset.refl _)
      · exact Or.inr (first _ py)
      · exact Or.inl (first _ px)
      · exact ih tail px py
  exact aux _ al.order hx hy

theorem Aligned.longer (al : Aligned i s bs r) (ch : Chain i s shadow bs)
    (hx : x ∈ r.frames) (inU : u ∈ x.reps) (outV : v ∉ x.reps) :
    r.time v < r.time u := by
  let f := fun y : Frame => (if u ∈ y.reps then y.band.width else 0) -
    (if v ∈ y.reps then y.band.width else 0)
  have nn (y : Frame) (hy : y ∈ r.frames) : 0 ≤ f y := by
    have nested := al.nested hx hy
    have pos := ch.pos _ (al.mem hy)
    have le : v ∈ y.reps → u ∈ y.reps := by
      intro h
      rcases nested with a|b
      · exact a inU
      · exact False.elim (outV (b h))
    unfold f;grind
  have pos : 0 < f x := by
    unfold f;rw [if_pos inU,if_neg outV]
    have := ch.pos _ (al.mem hx);grind
  have gt : 0 < total f r.frames := by
    obtain ⟨l,t,eq⟩ := List.append_of_mem hx
    rw [eq] at nn ⊢
    obtain ⟨a,b⟩ := List.forall_mem_append.mp nn
    have := total_nonneg a
    have := total_nonneg (List.forall_mem_cons.mp b).2
    rw [total_append,total];grind
  unfold f at gt
  rw [total_sub] at gt
  unfold Row.time;grind

theorem largest_present (al : Aligned i s bs r) (ch : Chain i s shadow bs)
    (yes : Positive i r.prior r.labels c) (hx : x ∈ r.frames)
    (mem : u ∈ c.ends.rest) (alive : u ∈ x.reps) : c.ends.seed ∈ x.reps := by
  rcases yes.greatest with seed|great
  · rw [seed];exact (al.past _ hx).root
  apply Classical.byContradiction
  intro no
  have diff := al.longer ch hx alive no
  have pos := yes.positive u mem
  have bound := great u mem
  unfold Row.labels at pos bound
  grind

theorem layer_weight (al : Aligned i s bs r) (ch : Chain i s shadow bs)
    (yes : Positive i r.prior r.labels c) (active : Joined i bs c.ends) (hx : x ∈ r.frames) :
    total (fun u => if u ∈ x.reps then x.band.width else 0) c.ends.rest ≤
      x.band.drop i c.ends := by
  let us := c.ends.rest.filter (fun u => decide (u ∈ x.reps))
  have bound : us.length + 1 ≤ x.band.count i c.ends := by
    by_cases empty : us = []
    · rw [empty];exact active _ (al.mem hx)
    obtain ⟨u,hu⟩ := List.exists_mem_of_ne_nil _ empty
    obtain ⟨tail,live⟩ := List.mem_filter.mp hu
    have seed := largest_present al ch yes hx tail (of_decide_eq_true live)
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp yes.distinct
    have short : us ⊆ c.ends.rest := List.filter_sublist.subset
    have distinct : (c.ends.seed::us).Nodup := List.nodup_cons.mpr
      ⟨fun mem => fresh (short mem),nd.sublist List.filter_sublist⟩
    have sub : c.ends.seed::us ⊆ (x.stage c.ends).inside := by
      refine List.cons_subset.mpr ⟨List.mem_filter.mpr
        ⟨seed,endpoint _ (E := c.ends) List.mem_cons_self⟩,?_⟩
      intro v hv
      exact List.mem_filter.mpr ⟨of_decide_eq_true (List.mem_filter.mp hv).2,
        endpoint _ (E := c.ends) (List.mem_cons_of_mem _ (short hv))⟩
    rw [← al.count hx]
    exact length_subset distinct sub
  have len (ys : List Nat) : total (fun _ => x.band.width) ys = (ys.length : Rat) * x.band.width := by
    induction ys with
    | nil => simp [total,Rat.zero_mul]
    | cons a ys ih => rw [total,ih,List.length_cons,Rat.natCast_add];grind
  have eq := len us
  unfold us at eq
  rw [filter_total] at eq
  simp only [decide_eq_true_eq] at eq
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr bound)
    (Rat.le_of_lt (ch.pos _ (al.mem hx)))
  rw [Rat.natCast_add] at le
  rw [eq,Band.drop];grind

theorem available_weight (al : Aligned i s bs r) (ch : Chain i s shadow bs)
    (yes : Positive i r.prior r.labels c) (active : Joined i bs c.ends) :
    0 < total r.labels c.ends.rest ∧ total r.labels c.ends.rest ≤ D i bs c.ends := by
  constructor
  · have pos := yes.positive
    have many := yes.many
    cases eq : c.ends.rest with
    | nil => contradiction
    | cons u us =>
      rw [eq] at pos
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp pos
      have := total_nonneg (xs := us) (f := r.labels) (fun v h => Rat.le_of_lt (tail v h))
      rw [total];grind
  · have eq : total r.labels c.ends.rest = total r.time c.ends.rest := by
      apply total_congr
      intro u hu
      have pos := yes.positive _ hu
      unfold Row.labels at *;split <;> grind
    rw [eq]
    unfold Row.time
    rw [History.exchange,D,← al.bands,total_map]
    have nn : 0 ≤ total (fun x : Frame => x.band.drop i c.ends -
        total (fun u => if u ∈ x.reps then x.band.width else 0) c.ends.rest) r.frames := by
      apply total_nonneg
      intro x hx
      have := layer_weight al ch yes active hx
      grind
    rw [total_sub] at nn
    grind

theorem Chain.distinct_endpoints (ch : Chain i s shadow bs) (pos : 0 < D i bs E) :
    crossesSet shadow E := by
  apply Classical.byContradiction
  intro no
  have same (u : Nat) (hu : u ∈ E.nodes) : shadow.color u = shadow.color E.seed :=
    Classical.byContradiction (fun ne => no ⟨u,hu,E.seed,List.mem_cons_self,ne⟩)
  have le (x : Band) (hx : x ∈ bs) : x.count i E ≤ 1 := by
    have nd := (ch.regular _ hx).team_nd
    have sub : (team i x.part).filter (hit x.part E) ⊆ [x.part.color E.seed] := by
      intro u hu
      obtain ⟨mem,hitU⟩ := List.mem_filter.mp hu
      obtain ⟨v,hv,eq⟩ := touches_iff.mp hitU
      exact List.mem_singleton.mpr (((ch.regular _ hx).team_mem mem).2.symm.trans
        (eq.symm.trans (ch.joins _ hx _ _ (same v hv))))
    exact length_subset (nd.sublist List.filter_sublist) sub
  have bound : 0 ≤ total (fun x => (0:Rat) - x.drop i E) bs := by
    apply total_nonneg
    intro x hx
    have v := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr (le x hx))
      (Rat.le_of_lt (ch.pos _ hx))
    dsimp only [Band.drop];grind
  rw [total_sub,total_zero (f := fun _ => 0) (fun _ _ => rfl)] at bound
  unfold D at pos;grind

end KMST.PrizeFlow
