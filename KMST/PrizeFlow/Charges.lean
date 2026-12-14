import KMST.PrizeFlow.Trim

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth

def integrate (i : Input) (bs : List Band) (P : Growth.Test) :=
  total (fun x => x.width * rate (group i x.part) P) bs

structure Charges (i : Input) (a : Budget) (bs : List Band) : Prop where
  mass_eq : ∀ P, mass a.trace P =
    total (fun x => x.width * rate (group i x.original) P) bs
  original : ∀ x ∈ bs, Regular i x.original
  survives : ∀ x ∈ bs, ∀ u, x.original.color u ∈ team i x.original →
    x.part.color u ∈ team i x.part

variable {i : Input} {p : Population} {a : Budget} {x : Band} {s : Cash} {bs : List Band}
  {e : Edge} {test : Test}

theorem sum_le {α : Type} {xs : List α} {f g : α → Rat}
    (le : ∀ x ∈ xs, f x ≤ g x) : total f xs ≤ total g xs := by
  have h := total_nonneg (xs := xs) (f := fun x => g x - f x)
    (by intro x hx;have := le x hx;grind)
  rw [total_sub] at h;grind

theorem Charges.advance (ch : Charges i a bs) (reg : Regular i a.cash)
    {d : Rat} (nn : 0 ≤ d) :
    Charges i (a.advance i d) (addBand a.cash d bs) := by
  by_cases pos : 0 < d
  · rw [addBand,if_pos pos]
    refine ⟨?_,?_,?_⟩
    · intro P
      simp only [Budget.advance,mass_extend,ch.mass_eq,total_append,total,Rat.add_zero]
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact ch.original _ hx
      obtain rfl := List.mem_singleton.mp hx;exact reg
    · intro x hx
      rcases List.mem_append.mp hx with hx|hx
      · exact ch.survives _ hx
      obtain rfl := List.mem_singleton.mp hx;exact fun _ h => h
  · have eq : d = 0 := by grind
    rw [addBand,if_neg pos]
    refine ⟨?_,ch.original,ch.survives⟩
    intro P
    simp only [Budget.advance,mass_extend,ch.mass_eq,eq,Rat.zero_mul,Rat.add_zero]

theorem charges_end (oracle : Oracle test i) :
    let s := (execute i (strategy test)).1
    Charges i s.budget s.data.bands := by
  refine (execute_induction (P := strategy test)
    (R := fun s => Ready test i s ∧ Charges i s.budget s.data.bands)
    ⟨initial_ready _ _,⟨fun _ => rfl,by simp [initial,strategy,openRows],
      by simp [initial,strategy,openRows]⟩⟩ ?_).2
  intro s ev ok hs event
  refine ⟨hs.1.step oracle ok event,?_⟩
  have sel := selected event
  cases ev with
  | ordinary z =>
    have adv := hs.2.advance ok.budget.regular (affordable sel.1 ok.cap).1
    change Charges i (act i s.budget z explicit.beta) (ordinary i s.budget.cash s.data z).bands
    simp only [act,ordinary]
    cases z.item with
    | payer _ => exact adv
    | edge e => exact ⟨adv.mass_eq,adv.original,adv.survives⟩
  | extra o =>
    have cert := hs.1.proposal oracle (Option.filter_eq_some_iff.mp sel.1).1
    refine ⟨?_,?_,?_⟩
    · intro P
      change mass s.budget.trace P = total _ (s.data.bands.map (Band.join i o.endpoints))
      rw [total_map];exact hs.2.mass_eq P
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact hs.2.original x hx
    · intro y hy u h
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
      exact (hs.1.ok.chain.regular _ hx).retro cert.allowed.1 (cert.active x hx)
        (.inl (hs.2.survives _ hx u h))

theorem Regular.vertex_rate (reg : Regular i s) (v : Nat) :
    rate (group i s) (contains v) = bit (decide (s.color v ∈ team i s)) := by
  have eq : (group i s).countP (contains v) = (team i s).count (s.color v) := by
    rw [group,List.count_eq_countP,List.countP_map]
    apply List.countP_congr
    intro x hx
    simp only [Function.comp_apply,contains,cell,(reg.team_mem hx).2,beq_iff_eq]
    exact eq_comm
  rw [Growth.rate_eq,eq,reg.team_nd.count]
  by_cases h : s.color v ∈ team i s <;> simp [h,bit]

theorem split_rate (i : Input) (ne : s.color e.u ≠ s.color e.v) :
    rate (group i s) (crosses e) =
    rate (group i s) (contains e.u) + rate (group i s) (contains e.v) := by
  have eq : ∀ c ∈ group i s, bit (crosses e c) =
      bit (contains e.u c) + bit (contains e.v c) := by
    intro c hc
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hc
    have aux (u v : Bool) (no : ¬(u = true ∧ v = true)) :
        bit (decide (u ≠ v)) = bit u + bit v := by
      cases u <;> cases v <;> simp [bit,Rat.zero_add,Rat.add_zero] at *
    apply aux
    rintro ⟨hu,hv⟩
    exact ne ((eq_of_beq hu).trans (eq_of_beq hv).symm)
  exact (total_congr eq).trans (total_add _ _ _)

theorem Record.edge_integral (h : Record i a p) (done : Complete i a.cash)
    {shadow : Cash} (ch : Chain i a.cash shadow p.bands)
    (cost : Charges i a p.bands) (he : e ∈ (trim i p).edges) :
    e.weight ≤ integrate i p.bands (crosses e) := by
  have mem := (h.pruning done).edges.subset he
  by_cases pos : 0 < e.weight
  · have old : e ∈ p.edges := by
      rcases List.mem_append.mp ((scan_spec h.valid).sub mem) with old|ln
      · exact old
      obtain ⟨o,_,he⟩ := List.mem_flatMap.mp ln
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
      exact False.elim ((by decide : ¬ (0:Rat) < 0) pos)
    apply Rat.le_trans (h.tight _ old).2
    rw [cost.mass_eq]
    apply sum_le
    intro x hx
    apply Rat.mul_le_mul_of_nonneg_left _ (by have := ch.pos _ hx;grind)
    by_cases same : x.original.color e.u = x.original.color e.v
    · rw [rate_zero (ss := group i x.original) (p := crosses e) (by
        intro c hc
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hc
        simp [crosses,cell,same])]
      exact rate_nonneg _ _
    obtain ⟨_,_,_,later⟩ := h.prefix_scan hx
    have ne : x.part.color e.u ≠ x.part.color e.v := fun eq => same (later e mem pos eq)
    have le (u : Nat) :
        rate (group i x.original) (contains u) ≤ rate (group i x.part) (contains u) := by
      rw [(cost.original _ hx).vertex_rate,(ch.regular _ hx).vertex_rate]
      have := cost.survives x hx u
      unfold bit;grind
    rw [split_rate i same,split_rate i ne]
    have := le e.u
    have := le e.v
    grind
  · have nn : 0 ≤ integrate i p.bands (crosses e) :=
      total_nonneg (fun _ hx => Rat.mul_nonneg (by have := ch.pos _ hx;grind) (rate_nonneg _ _))
    grind

def finalTrace (i : Input) : List Band → Trace
  | [] => []
  | x :: xs => extend (finalTrace i xs) (group i x.part) x.width

theorem mass_integral (i : Input) (bs : List Band) (P : Growth.Test) :
    mass (finalTrace i bs) P = integrate i bs P := by
  unfold integrate
  induction bs with
  | nil => rfl
  | cons x xs ih => rw [finalTrace,mass_extend,ih,total,Rat.add_comm]

theorem Record.ordinary_bound (h : Record i a p) (done : Complete i a.cash)
    {shadow : Cash} (ch : Chain i a.cash shadow p.bands) (cost : Charges i a p.bands) :
    (trim i p).cost ≤ 2 * integrate i p.bands (meets i (trim i p).vertices) := by
  let t := trim i p
  let P := meets i t.vertices
  have bound (bs : List Band) (sub : bs ⊆ p.bands) :
      fullLoad (finalTrace i bs) t.edges ≤ 2 * mass (finalTrace i bs) P := by
    induction bs with
    | nil => rw [finalTrace,fullLoad,load_nil,mass,total];grind
    | cons x xs ih =>
      obtain ⟨hx,tail⟩ := List.cons_subset.mp sub
      have le := ih tail
      have dt : 0 ≤ x.width := by have := ch.pos _ hx;grind
      have pay := Rat.mul_le_mul_of_nonneg_left (h.degree done hx (ch.regular _ hx)) dt
      rw [finalTrace,fullLoad_extend,mass_extend]
      unfold t P at *
      grind
  rw [← mass_integral]
  refine Rat.le_trans ?_ (bound _ (List.Subset.refl _))
  apply sum_le
  intro e he
  simpa [mass_integral] using h.edge_integral done ch cost he

end KMST.PrizeFlow
