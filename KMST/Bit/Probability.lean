import KMST.Bit.Bill

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.Bit
open Growth PrizeFlow Support

variable {s : PrizeFlow.State Population} {i : Input} {N d b n : Nat}
  {test : PrizeFlow.Test} {z : Alarm} {o : Offer} {e : Event}

theorem clock_probabilities (hn : i.G.n ≤ N) (old : Masses n s.data.rows)
    (fit : StateFit i d (ledgerBits N) s) (ready : Ready test i s) (ok : Valid i s)
    (clk : PrizeFlow.next i s.budget = some z)
    (after : StateFit i b (ledgerBits N) (applyEvent i (strategy test) s (.ordinary z)))
    (size : (applyEvent i (strategy test) s (.ordinary z)).data.bands.length ≤ limit N) :
    Masses (n+addBits N) (applyEvent i (strategy test) s (.ordinary z)).data.rows := by
  let t := applyEvent i (strategy test) s (.ordinary z)
  let c := PrizeFlow.spend s.budget.cash z.time
  let q := wait i s.budget.cash z.time s.data
  have waiting := ready.ok.waiting ok.budget.regular (affordable clk ok.cap)
  have before : Masses n q.rows := old.map (pass i s.budget.cash z.time)
  have rows : t.data.rows = (ordinary i s.budget.cash s.data z).rows := rfl
  change Masses _ t.data.rows
  rw [rows,ordinary]
  cases eq : z.item with
  | payer => exact before.mono (Nat.le_add_right _ _)
  | edge a =>
    have ha := valid_pair (edge_hit clk ok.cap eq).1
    have bal : t.budget.cash = merge i c (pair a) 0 := by
      change (act i s.budget z explicit.beta).cash = _
      simp only [act,eq,Budget.add,Rat.mul_zero]
      rfl
    have bands : t.data.bands = q.bands := by
      change (ordinary i s.budget.cash s.data z).bands = _
      rw [ordinary,eq];rfl
    obtain ⟨f,pf,lf,time⟩ := fit.budget.proposal fit.edges (pad_vertices hn) (listed clk)
    have wide := fit.widen pf lf
    have dt : On (d*f) (ledgerBits N+padding N+1) z.time :=
      time.mono (by omega)
    have funds : Funds (d*f) (poolBits N) c :=
      (wide.budget.funds.mono (Nat.le_succ _)).spend dt
    have cap : d*f ≤ 2^poolBits N :=
      Nat.le_trans wide.bound (Nat.pow_le_pow_right (by decide) (by unfold poolBits;omega))
    change Masses _ (update i.vertices (account i (merge i c (pair a) 0))
      (PrizeFlow.cast i c (pair a)) q.rows)
    rw [← bal]
    apply after_branch hn before waiting.size waiting.law after size
    intro w hw
    have al : Aligned i c q.bands w.item := waiting.aligned w hw
    have spec := cast_spec al ha
    refine ⟨spec.1,cast_size al _,?_⟩
    intro y hy
    refine ⟨cast_bits al _ hn wide.pos cap funds y hy,?_⟩
    rw [bal,bands]
    exact (spec.2.1 _ hy).1

theorem purchase_probabilities (hn : i.G.n ≤ N) (old : Masses n s.data.rows)
    (fit : StateFit i d (ledgerBits N) s) (len : s.data.bands.length ≤ limit N)
    (ready : Ready test i s) (cert : Certified i s o)
    (after : StateFit i b (ledgerBits N) (applyEvent i (strategy test) s (.extra o)))
    (size : (applyEvent i (strategy test) s (.extra o)).data.bands.length ≤ limit N) :
    Masses (n+addBits N) (applyEvent i (strategy test) s (.extra o)).data.rows := by
  let t := applyEvent i (strategy test) s (.extra o)
  let op := operation i s.budget.cash o.endpoints
  let out := revise i s.budget.cash o.endpoints
  change Masses _ (update i.vertices (account i t.budget.cash)
    (History.extend op out explicit.beta) s.data.rows)
  apply after_branch hn old ready.ok.size ready.ok.law after size
  intro w hw
  have al := ready.ok.aligned w hw
  have legal := ready.ok.legal cert.active cert.allowed.2.2 cert.price _ hw
  have law := legal.law beta_pos parameters_valid.beta_bounds.2
  refine ⟨law.1.push _,?_,?_⟩
  · rw [History.extend,push,List.length_map]
    exact Nat.le_trans law.2.1 (Nat.le_succ _)
  intro y hy
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
  have small := operation_bits fit hn al len legal _ hu
  have child := al.revise ready.ok.chain cert.allowed.1 legal beta_pos parameters_valid.beta_bounds.2 hu
  rw [← cert.price] at child
  exact ⟨small,child⟩

theorem probability_step (hn : i.G.n ≤ N) (old : Masses n s.data.rows)
    (fit : StateFit i d (ledgerBits N) s) (len : s.data.bands.length ≤ limit N)
    (oracle : Oracle test i) (ready : Ready test i s) (ok : Valid i s)
    (ev : event i (strategy test) s = some e)
    (after : StateFit i b (ledgerBits N) (applyEvent i (strategy test) s e))
    (size : (applyEvent i (strategy test) s e).data.bands.length ≤ limit N) :
    Masses (n+addBits N) (applyEvent i (strategy test) s e).data.rows := by
  have choice := PrizeFlow.selected ev
  cases e with
  | ordinary z => exact clock_probabilities hn old fit ready ok choice.1 after size
  | extra o =>
    have cert := ready.proposal oracle (Option.filter_eq_some_iff.mp choice.1).1
    exact purchase_probabilities hn old fit len ready cert after size

theorem loop_one_more (i : Input) (test : PrizeFlow.Test) (s : PrizeFlow.State Population)
    (m : Nat) :
    let P := strategy test
    let t := (PrizeFlow.loop i P m s).1
    (PrizeFlow.loop i P (m+1) s).1 =
      match event i P t with
      | none => t
      | some e => applyEvent i P t e := by
  dsimp only
  induction m generalizing s with
  | zero => rw [PrizeFlow.loop,PrizeFlow.loop];cases event i (strategy test) s <;> rfl
  | succ m ih =>
    conv => lhs;rw [PrizeFlow.loop]
    conv => rhs;rw [PrizeFlow.loop]
    cases hit : event i (strategy test) s with
    | none => dsimp only;rw [hit]
    | some e => exact ih _

theorem execution_probabilities {m : Nat} (src : Source N i) (price : Small (priceBits N) i.price)
    (oracle : Oracle test i) (cap : m ≤ limit i.G.n) :
    Masses (addBits N*m) (snapshot i test m).data.rows := by
  induction m with
  | zero =>
    refine ⟨1,Nat.zero_lt_one,Nat.pow_pos (by decide),?_⟩
    intro w hw
    change w ∈ (openRows i).rows at hw
    simp only [openRows,pureRow,List.mem_singleton] at hw
    subst w
    exact Param.Word.self 1
  | succ m ih =>
    have smaller := Nat.le_of_succ_le cap
    obtain ⟨len,ready,ok,d,fit⟩ := execution_fit src price oracle smaller
    obtain ⟨size,_,_,b,after⟩ := execution_fit src price oracle cap
    have eq : snapshot i test (m+1) =
        match event i (strategy test) (snapshot i test m) with
        | none => snapshot i test m
        | some e => applyEvent i (strategy test) (snapshot i test m) e :=
      loop_one_more i test _ m
    rw [eq] at after size ⊢
    rw [Nat.mul_succ]
    cases hit : event i (strategy test) (snapshot i test m) with
    | none => exact (ih smaller).mono (Nat.le_add_right _ _)
    | some e =>
      rw [hit] at after size
      exact probability_step src.vertices (ih smaller) fit len oracle ready ok hit after size

theorem closure_oracle {G : Graph} {R : List Nat} (eq : i.G = Metric.closure G R) :
    Oracle KMST.Test.metricTest i := by
  have pos : 0 < i.G.n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.validRoot
  rw [eq] at pos
  refine ⟨KMST.Test.metric_tests,?_,?_⟩
  · rw [eq];exact Metric.closure_connected _ pos
  rw [eq];exact Second.complete _ _

/-- Common polynomial bound for every prefix of every concrete prize call.
Old and new labels and accounts use one denominator. The distribution
masses have their own common denominator. -/
theorem prize_controls :
    ∃ K e, ∀ (G : Graph) (k d : Nat) (B : Rat) (A R : List Nat) (i : Input),
      Connected G → (B,A) ∈ Driver.keys G.n (bits (G.encode k)) d →
      Metric.Region G R → i.G = Metric.closure G R →
      ∀ z x, First.sweep i B k = .purchase z x →
      let u := Param.point i (First.priceLine B) z
      ∀ t ≤ limit u.G.n,
      let s := snapshot u KMST.Test.metricTest t
      let M := Driver.envelope K e (bits (G.encode k))
      Masses M s.data.rows ∧ s.data.rows.length ≤ bits (G.encode k) + 1 ∧
        ∃ f, 0 < f ∧ f ≤ 2^M ∧
          ∀ w ∈ s.data.rows, ∀ v, On f M (w.item.prior v) ∧ On f M (w.item.labels v) ∧
            On f M (account u s.budget.cash w.item v) := by
  obtain ⟨K,e,bound⟩ := account_poly.add probability_poly
  refine ⟨K,e,?_⟩
  intro G k d B A R i conn key reg eq z x hit u t ht s M
  let N := bits (G.encode k)
  have le : accountBits N + probabilityBits N ≤ M := bound N
  obtain ⟨src,price,_,_⟩ := purchase_input conn key reg eq hit
  have oracle : Oracle KMST.Test.metricTest u := closure_oracle eq
  obtain ⟨f,pos,cap,len,acc⟩ := execution_accounts src price oracle ht
  have prob := execution_probabilities src price oracle ht
  have width : accountBits N ≤ M := by omega
  have high : addBits N * t ≤ probabilityBits N :=
    Nat.mul_le_mul_left _ (Nat.le_trans ht (limit_le src.vertices))
  refine ⟨prob.mono (Nat.le_trans high (Nat.le_trans (Nat.le_add_left _ _) le)),
    len,f,pos,Nat.le_trans cap (Nat.pow_le_pow_right (by decide) width),?_⟩
  intro w hw v
  obtain ⟨a,b,c⟩ := acc _ hw v
  exact ⟨a.mono width,b.mono width,c.mono width⟩

end KMST.Bit
