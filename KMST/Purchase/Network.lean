import KMST.Purchase.Restore

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A fixed edge list throughout the purchase search. The second copy
of an ordinary edge has its ordinary length when off, length zero when
on, and a linear fraction during its one moving step. -/
namespace KMST.Purchase
open Growth

def Complete (G : Graph) := ∀ u < G.n, ∀ v < G.n, ∃ e ∈ G.edges, e.u = u ∧ e.v = v

def amount (done moving : List Parcel) (a : Rat) (e : Edge) :=
  if Supports done e then 0 else if Supports moving e then a * e.weight else e.weight

def alter (done moving : List Parcel) (a : Rat) (e : Edge) : Edge :=
  ⟨e.u,e.v,if 0 ≤ amount done moving a e then amount done moving a e else 0,by split <;> grind⟩

def network (i : Input) (done moving : List Parcel) (a : Rat) : Input where
  G := ⟨i.G.n,i.G.edges ++ i.G.edges.map (alter done moving a),by
    intro e he
    rcases List.mem_append.mp he with h|h
    · exact i.G.endpoints _ h
    · obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h;exact i.G.endpoints w hw⟩
  root := i.root
  validRoot := i.validRoot
  required := i.required
  price := i.price
  priceNonneg := i.priceNonneg

def enabled (i : Input) (ps : List Parcel) := network i ps [] 0

variable {i : Input} {done moving ps : List Parcel} {a tol : Rat}
  {e : Edge} {X : List Nat} {G H : Graph} {xs : List Nat} {es : List Edge}

theorem supports_append : Supports (done ++ moving) e ↔ Supports done e ∨ Supports moving e := by
  simp [Supports,List.mem_append,or_and_right,exists_or]

theorem alter_eq (done moving : List Parcel) (e : Edge) (nn : 0 ≤ a) :
    (alter done moving a e).weight = amount done moving a e := by
  have ge : 0 ≤ amount done moving a e := by
    unfold amount
    split
    · exact Rat.le_refl
    · split
      · exact Rat.mul_nonneg nn e.nonneg
      · exact e.nonneg
  exact if_pos ge

theorem same_switch {d m d' m' : List Parcel} {a b : Rat}
    (eq : ∀ e ∈ i.G.edges, amount d m a e = amount d' m' b e) :
    network i d m a = network i d' m' b := by
  have same : i.G.edges.map (alter d m a) = i.G.edges.map (alter d' m' b) := by
    apply List.map_congr_left
    intro e he
    unfold alter
    simp only [eq _ he]
  unfold network
  simp only [same]

theorem start_switch (i : Input) (done moving : List Parcel) :
    network i done moving 1 = enabled i done := by
  apply same_switch
  intro e _
  have no : ¬ Supports [] e := by simp [Supports]
  simp [amount,no,Rat.one_mul]

theorem finish_switch (i : Input) (done moving : List Parcel) :
    network i done moving 0 = enabled i (done ++ moving) := by
  apply same_switch
  intro e _
  have no : ¬ Supports [] e := by simp [Supports]
  by_cases hd : Supports done e <;> by_cases hm : Supports moving e <;>
    simp [amount,supports_append,hd,hm,no,Rat.zero_mul]

theorem enabled_eq (i : Input) (eq : ∀ e, Supports ps e ↔ Supports done e) :
    enabled i ps = enabled i done := by
  apply same_switch
  intro e _
  by_cases hit : Supports ps e
  · simp [amount,hit,(eq e).mp hit]
  · have no : ¬Supports done e := fun h => hit ((eq e).mpr h)
    simp [amount,hit,no]

theorem enabled_perm (i : Input) (perm : ps.Perm done) : enabled i ps = enabled i done := by
  apply enabled_eq
  intro e;simp only [Supports,perm.mem_iff]

theorem control (i : Input) (done moving : List Parcel) (a : Rat) :
    Controlled i.G (network i done moving a).G (done ++ moving) := by
  refine ⟨rfl,?_⟩
  intro e he
  rcases List.mem_append.mp he with h|h
  · exact Or.inl h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  by_cases yes : Supports (done ++ moving) b
  · exact Or.inr yes
  have no := not_or.mp (mt supports_append.mpr yes)
  have same : alter done moving a b = b := by
    simp [alter,amount,no.1,no.2,b.nonneg]
  rw [same];exact Or.inl hb

theorem network_ext (complete : Complete i.G) (valid : i.fixed ⊆ i.vertices)
    (link : ∀ p ∈ done ++ moving, Linked i tol X p) (a : Rat) :
    Augment.Extension i (network i done moving a) (done.flatMap Parcel.nodes) := by
  refine ⟨rfl,rfl,rfl,rfl,valid,fun _ he => List.mem_append_left _ he,?_,?_⟩
  · intro e he no
    obtain ⟨p,hp,_,eq⟩ := ((control i done moving a).2 e he).resolve_left no
    exact Or.inr (eq.symm ▸ (link p hp).fixed)
  · intro v hv _
    obtain ⟨p,hp,hit⟩ := List.mem_flatMap.mp hv
    have bound := link _ (List.mem_append_left _ hp)
    have left : v < i.G.n := by
      have members : ∀ w ∈ p.part.nodes, w < i.G.n := by
        intro w hw
        let S := fun x => decide (x < i.G.n)
        have closed : ∀ e ∈ p.part.edges, S e.u = S e.v := by
          intro e he
          obtain ⟨hu,hv⟩ := Graph.oriented_bounds (bound.sound.input he)
          simp [S,hu,hv]
        have center : p.part.center < i.G.n := by
          rw [← bound.center];exact (i.G.endpoints _ bound.input).1
        exact of_decide_eq_true ((bound.sound.reach S closed _ hw).trans (decide_eq_true center))
      exact members _ hit
    obtain ⟨e,he,ev,ef⟩ := complete v left p.link.v (i.G.endpoints _ bound.input).2
    have active : Supports done e := ⟨_,hp,ev.symm ▸ hit,ef⟩
    refine ⟨alter done moving a e,List.mem_append_right _ (List.mem_map_of_mem he),ev,
      ef.symm ▸ bound.fixed,?_⟩
    simp [alter,amount,active]

theorem enlarge (sz : G.n = H.n) (old : G.edges ⊆ H.edges)
    (tree : Builds G xs es) : Builds H xs es := by
  induction tree with
  | start h => exact .start (sz ▸ h)
  | attach _ he hu hv ih =>
    apply Builds.attach ih _ hu hv
    rcases List.mem_append.mp he with input|flip
    · exact List.mem_append_left _ (old input)
    · obtain ⟨f,hf,rfl⟩ := List.mem_map.mp flip
      exact List.mem_append_right _ (List.mem_map_of_mem (old hf))

theorem connected (conn : Connected i.G) (done moving : List Parcel) (a : Rat) :
    Connected (network i done moving a).G := by
  obtain ⟨t,ft⟩ := conn
  exact ⟨t,enlarge (G := i.G) (H := (network i done moving a).G) rfl
    (fun _ h => List.mem_append_left _ h) ft.tree,ft.quota⟩

theorem short (short : Short i tol) (done moving : List Parcel) (a : Rat) :
    Short (network i done moving a) tol := by
  intro v hv
  obtain ⟨e,he,ok⟩ := short v hv
  exact ⟨_,List.mem_append_left _ he,ok⟩

end KMST.Purchase
