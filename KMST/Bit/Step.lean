import KMST.Bit.Population

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.Bit
open Growth PrizeFlow

def incrementBits (p : Nat) := 4*p+(storage explicit.beta+32)

variable {i : Input} {d n p : Nat} {s : PrizeFlow.State Population}
  {test : PrizeFlow.Test} {o : Offer} {z : Alarm} {e : Event}

theorem StateFit.ordinary (fit : StateFit i d n s) (len : s.data.bands.length ≤ 2^p)
    (bound : i.G.n+1 ≤ 2^p) (ready : Ready test i s) (ok : Valid i s)
    (hit : PrizeFlow.next i s.budget = some z) :
    let t := applyEvent i (strategy test) s (.ordinary z)
    t.data.bands.length ≤ s.data.bands.length + 1 ∧
      ∃ b, StateFit i b (n+incrementBits p) t := by
  intro t
  obtain ⟨f,pos,small,time⟩ := fit.budget.proposal fit.edges bound (listed hit)
  let m := n+p+1
  have step : m+p+1+p+2 ≤ n+incrementBits p := by unfold m incrementBits;omega
  have h : StateFit i (d*f) m s := (fit.widen pos small).mono (Nat.le_succ _)
  have dt : On (d*f) m z.time := time.mono (by unfold m;omega)
  have bands : t.data.bands = addBand s.budget.cash z.time s.data.bands := by
    change (PrizeFlow.ordinary i s.budget.cash s.data z).bands = _
    rw [PrizeFlow.ordinary];cases z.item <;> rfl
  constructor
  · rw [bands,addBand];split <;> simp
  refine ⟨d*f,StateFit.mono (n := m+p+1+p+2) ?_ step⟩
  have up : m ≤ m+p+1+p+2 := by omega
  refine ⟨h.pos,Nat.le_trans h.bound (Nat.pow_le_pow_right (by decide) up),
    fun _ he => (h.edges _ he).mono up,h.budget.act bound dt,h.shadow.mono up,?_,?_⟩
  · rw [bands,addBand]
    split
    · intro x hx
      rcases List.mem_append.mp hx with mem|hx
      · exact (h.bands _ mem).mono up
      obtain rfl := List.mem_singleton.mp hx
      exact BandFit.mono ⟨dt,h.budget.funds,h.budget.funds⟩ up
    · exact fun _ hx => (h.bands _ hx).mono up
  intro y hy v
  obtain ⟨w,hw,_,_,ancestor⟩ := (ready.ok.ordinary ok.budget.regular ok.cap hit).2 y hy
  rw [ancestor,pass]
  dsimp only
  split
  · exact (h.labels len (ready.ok.aligned _ hw) _).mono (by omega)
  · exact (h.prior _ hw _).mono up

theorem beta_size : Small (storage explicit.beta) explicit.beta := stored _

theorem StateFit.extra (fit : StateFit i d n s) (len : s.data.bands.length ≤ 2^p)
    (bound : i.G.n+1 ≤ 2^p) (ready : Ready test i s) (ok : Valid i s)
    (cert : Certified i s o) :
    let t := applyEvent i (strategy test) s (.extra o)
    t.data.bands.length ≤ s.data.bands.length + 1 ∧
      ∃ b, StateFit i b (n+incrementBits p) t := by
  intro t
  have drop : On d (n+p+1+p) o.drop := by rw [cert.price];exact fit.discount len bound _
  let f := explicit.beta.den
  let m := n+p+1+p+(storage explicit.beta)
  have step : m+p+2 ≤ n+incrementBits p := by unfold m incrementBits;omega
  have h : StateFit i (d*f) m s :=
    (fit.widen explicit.beta.den_pos beta_size.2).mono (by unfold m;omega)
  have now : On (d*f) m o.drop := drop.widen beta_size.2
  have bonus : On (d*f) m (explicit.beta * o.drop) := by
    rw [Rat.mul_comm];exact drop.mul (On.self beta_size)
  have bands : t.data.bands = s.data.bands.map (Band.join i o.endpoints) := rfl
  refine ⟨by rw [bands,List.length_map];omega,d*f,StateFit.mono (n := m+p+2) ?_ step⟩
  have up : m ≤ m+p+2 := by omega
  refine ⟨h.pos,Nat.le_trans h.bound (Nat.pow_le_pow_right (by decide) up),
    fun _ he => (h.edges _ he).mono up,h.budget.add bound _ now bonus,
    (h.shadow.merge bound o.endpoints (.zero _ _)).mono (by omega),?_,?_⟩
  · rw [bands]
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact ((h.bands _ ha).join bound _).mono (by omega)
  intro y hy v
  obtain ⟨w,hw,c,_,eq⟩ := (ready.ok.purchase_spec ok.budget.regular ok.shadow
    cert.allowed.1 cert.active cert.allowed.2.2 cert.price).2.2 y hy
  rw [eq]
  exact (h.prior _ hw _).mono up

theorem StateFit.step (fit : StateFit i d n s) (len : s.data.bands.length ≤ 2^p)
    (bound : i.G.n+1 ≤ 2^p) (oracle : Oracle test i) (ready : Ready test i s)
    (ok : Valid i s) (hit : event i (strategy test) s = some e) :
    let t := applyEvent i (strategy test) s e
    t.data.bands.length ≤ s.data.bands.length + 1 ∧
      ∃ b, StateFit i b (n+incrementBits p) t := by
  have sel := PrizeFlow.selected hit
  cases e with
  | ordinary z => exact fit.ordinary len bound ready ok sel.1
  | extra o =>
    exact fit.extra len bound ready ok (ready.proposal oracle (Option.filter_eq_some_iff.mp sel.1).1)

end KMST.Bit
