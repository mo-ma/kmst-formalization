import KMST.Test.Sweep

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth PrizeFlow

def Agrees (old h : Labels) (us : List Nat) := ∀ u ∈ us, old u = h u

def Member (xs : List Slot) (h : Labels) (u : Nat) :=
  ∃ a ∈ xs, a.active h u = true

structure Success (r : Nat) (h old : Labels) (xs : List Slot) (G H : Graph) (c : Connection) : Prop where
  allowed : c.ends.nodes.Nodup
  many : c.ends.rest ≠ []
  counted : ∀ u ∈ c.ends.rest, Member xs h u
  highest : c.ends.seed = r ∨
    (Member xs h c.ends.seed ∧ ∀ u ∈ c.ends.rest, h u ≤ h c.ends.seed)
  tree : Joins G c.ends.nodes c.path
  price : c.path.cost ≤ explicit.alpha * total h c.ends.rest
  track : Agrees old h c.ends.nodes → Marked H c.path

variable {r u : Nat} {h old : Labels} {xs : List Slot} {G H : Graph}
  {a : Slot} {c : Connection} {E : PrizeFlow.Set}

theorem Agrees.sub {us vs : List Nat} (eq : Agrees old h us) (incl : vs ⊆ us) :
    Agrees old h vs := fun _ hu => eq _ (incl hu)

theorem Member.later (hm : Member xs h u) (a : Slot) : Member (a :: xs) h u := by
  obtain ⟨b,hb,yes⟩ := hm
  exact ⟨_,List.mem_cons_of_mem _ hb,yes⟩

theorem Member.greater (hm : Member xs h u) (gap : ∀ b ∈ xs, a.high ≤ b.low) :
    a.high ≤ h u := by
  obtain ⟨b,hb,yes⟩ := hm
  exact Rat.le_trans (gap _ hb) (Slot.mem.mp yes).1

theorem Member.positive (hm : Member xs h u) (valid : ∀ a ∈ xs, a.Valid) : 0 < h u := by
  obtain ⟨b,hb,yes⟩ := hm
  exact (valid b hb).live yes

theorem transfer (eq : Agrees old h E.nodes) (allow : admissible (a.scale r h) E) :
    admissible (a.scale r old) E ∧ total old E.rest = total h E.rest := by
  have seed := eq _ List.mem_cons_self
  have rest := fun u hu => eq u (List.mem_cons_of_mem _ hu)
  have act (u : Nat) (hu : u ∈ E.nodes) :
      a.active h u = true → a.active old u = true := by rw [Slot.mem,Slot.mem,eq _ hu];exact id
  obtain ⟨nd,many,selected,top⟩ := allow
  refine ⟨⟨nd,many,fun u hu => act _ (List.mem_cons_of_mem _ hu) (selected u hu),?_⟩,total_congr rest⟩
  rcases top with root|⟨paid,max⟩
  · exact .inl root
  refine .inr ⟨act _ List.mem_cons_self paid,?_⟩
  intro u hu
  change old u ≤ old E.seed
  rw [seed,rest u hu];exact max _ hu

theorem first_success (yes : Accepts (a.scale r h) G c) (conn : Connected H)
    (size : H.n = G.n) (no : Rejects (a.scale r old) H) (xs : List Slot) :
    Success r h old (a :: xs) G H (startConnection H c) := by
  obtain ⟨valid,small,allow,minimal,cheap⟩ := yes
  obtain ⟨tree,cover⟩ := minimal.feasible
  obtain ⟨join,price,marked⟩ := promoted conn size tree (cover List.mem_cons_self)
  refine ⟨allow.1,allow.2.1,fun u hu => ⟨a,List.mem_cons_self,allow.2.2.1 _ hu⟩,?_,
    ⟨join.1,List.Subset.trans cover join.2⟩,Rat.le_trans price cheap,?_⟩
  · rcases allow.2.2.2 with hr|⟨ha,le⟩
    · exact .inl hr
    · exact .inr ⟨⟨a,List.mem_cons_self,ha⟩,le⟩
  intro eq
  obtain ⟨oldValid,sums⟩ := transfer (h := h) (old := old) (E := c.ends) eq allow
  apply marked
  intro stable
  have le := stable.tree conn size minimal.feasible List.mem_cons_self
  have sub : c.ends.nodes ⊆ List.range H.n := by rw [size];exact valid
  have prior := no c.ends sub small oldValid _
    (steiner_spec conn List.mem_cons_self sub).feasible
  change explicit.alpha * total old c.ends.rest < _ at prior
  rw [sums] at prior
  exact (show ∀ a b c : Rat, a ≤ b → b ≤ c → c < a → False by intros;grind)
    _ _ _ le cheap prior

private theorem join_price {a b c d e f g : Rat} (cost : a ≤ b+c*d) (price : b ≤ e*f)
    (pay : c*d ≤ e*d) (eq : g = f+d) : a ≤ e*g := by rw [eq,show e*(f+d) = e*f+e*d by grind];grind

theorem Success.descend (_valid : a.Valid) (gap : ∀ b ∈ xs, a.high ≤ b.low)
    (size : H.n = G.n) (cur : Failed (a.scale r h) G) (prior : Failed (a.scale r old) H)
    (got : Success r h old xs (change (a.scale r h) G) (change (a.scale r old) H) c) :
    Success r h old (a :: xs) G H (Test.descend (a.scale r h) G H c) := by
  let q := a.scale r h
  let us := (unroll q G c.path.edges).ids
  have par := parallel a r h old size
  obtain ⟨lab,tree,le,track⟩ := par.lift cur prior got.tree.1 (got.tree.2 List.mem_cons_self)
  have less (u : Nat) (hu : u ∈ us) : h u < a.high := (Slot.mem.mp (lab.mem _ hu).2).2
  have away (v : Nat) (hv : v ∈ c.ends.nodes) (hu : v ∈ us) : False := by
    have before := less v hu
    have larger : a.high ≤ h v := by
      rcases List.mem_cons.mp hv with rfl|rest
      · rcases got.highest with root|top
        · exact False.elim (lab.away cur.ok.1 (show r ∈ us by rw [← root];exact hu))
        · exact top.1.greater gap
      · exact (got.counted _ rest).greater gap
    exact (show ∀ x y : Rat, x < y → y ≤ x → False by intros;grind) _ _ before larger
  have shape : (Test.descend q G H c).ends.nodes = c.ends.nodes ++ us := rfl
  have add : total h (c.ends.rest ++ us) = total h c.ends.rest + total h us := total_append _ _ _
  have cap := Rat.mul_le_mul_of_nonneg_right reward_alpha (lab.nonnegative cur.ok.1)
  refine ⟨?_,?_,?_,?_,⟨tree.1,?_⟩,join_price le got.price cap add,?_⟩
  · rw [shape]
    exact List.nodup_append.mpr ⟨got.allowed,lab.nd,fun _ hv _ hu eq => away _ hv (eq ▸ hu)⟩
  · change c.ends.rest ++ us ≠ []
    simp [got.many]
  · intro u hu
    rcases List.mem_append.mp hu with prev|new
    · exact (got.counted _ prev).later a
    · exact ⟨_,List.mem_cons_self,(lab.mem _ new).2⟩
  · rcases got.highest with root|⟨top,ge⟩
    · exact .inl root
    refine .inr ⟨top.later a,?_⟩
    intro v hv
    rcases List.mem_append.mp hv with prev|new
    · exact ge _ prev
    · exact Rat.le_trans (Rat.le_of_lt (less _ new)) (top.greater gap)
  · rw [shape]
    intro v hv
    apply tree.2
    exact List.mem_append.mpr ((List.mem_append.mp hv).imp (fun h => got.tree.2 h) id)
  · intro agree
    rw [shape] at agree
    exact track (got.track (agree.sub (fun _ h => List.mem_append_left _ h)))
      (agree.sub (fun _ h => List.mem_append_right _ h))

theorem sweep_success (valid : ∀ a ∈ xs, a.Valid)
    (ordered : xs.Pairwise (fun a b => a.high ≤ b.low))
    (cur : Connected G) (prior : Connected H) (size : H.n = G.n)
    (hr : r < G.n) (hz : h r = 0) (oz : old r = 0)
    (clear : Clear r old xs H) (yes : sweep r h old xs G H = some c) :
    Success r h old xs G H c := by
  induction xs generalizing c G H with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp valid
    obtain ⟨gap,order⟩ := List.pairwise_cons.mp ordered
    rw [Clear] at clear
    have no := rejects prior clear.1
    simp only [sweep] at yes
    cases result : directTest (a.scale r h) G with
    | some conn =>
      rw [result] at yes
      cases yes
      exact first_success (accepts cur result) prior size no xs
    | none =>
      rw [result] at yes
      obtain ⟨conn,got,rfl⟩ := Option.map_eq_some_iff.mp yes
      have before : r < H.n := by rw [size];exact hr
      exact Success.descend ok gap size ⟨cur,ok.bounded hr hz,rejects cur result⟩
        ⟨prior,ok.bounded before oz,no⟩
        (ih rest order (change_conn _ cur) (change_conn _ prior) size hr clear.2 got)

theorem Success.positive {i : Input} (got : Success i.root h old xs i.G i.G c)
    (conn : Connected i.G) (valid : ∀ a ∈ xs, a.Valid)
    (hz : h i.root = 0) (oz : old i.root = 0) : Positive i old h c := by
  obtain ⟨tree,cover⟩ := got.tree
  refine ⟨fun _ h => List.mem_range.mpr (tree.valid _ (cover h)),got.allowed,
    got.many,fun _ hu => (got.counted _ hu).positive valid,
    got.highest.imp_right And.right,tree,cover,got.price,?_⟩
  apply Classical.byContradiction
  intro no
  have fixed : Agrees old h c.ends.nodes := by
    intro u hu
    by_cases root : u = i.root
    · rw [root,hz,oz]
    have member : Member xs h u := by
      rcases List.mem_cons.mp hu with rfl|other
      · exact (got.highest.resolve_left root).1
      · exact got.counted _ other
    exact Classical.byContradiction (fun ne => no ⟨u,hu,member.positive valid,ne⟩)
  obtain ⟨e,first,fell⟩ := got.track fixed
  have le := direct_distance conn (tree.in_graph first.mem)
  have lt : e.weight < Metric.distance i.G e.u e.v := of_decide_eq_true fell
  exact (show ∀ a b : Rat, a ≤ b → b < a → False by intros;grind) _ _ le lt

end KMST.Test
