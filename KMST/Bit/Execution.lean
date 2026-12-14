import KMST.Bit.Step
import KMST.Test.Solve

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.Bit
open Growth PrizeFlow

def padding (N : Nat) := limit N + N + 1
def ledgerBits (N : Nat) := initialBits N + incrementBits (padding N) * limit N
def accountBits (N : Nat) := ledgerBits N + padding N + 1

theorem limit_poly : Poly limit :=
  ((Poly.input.add Poly.input).mul (Poly.input.add (Poly.fixed 1))).add Poly.input

theorem pad_poly : Poly padding := (limit_poly.add Poly.input).add (Poly.fixed 1)

theorem ledger_poly : Poly ledgerBits :=
  initial_poly.add ((((Poly.fixed 4).mul pad_poly).add (Poly.fixed (storage explicit.beta+32))).mul limit_poly)

theorem account_poly : Poly accountBits :=
  (ledger_poly.add pad_poly).add (Poly.fixed 1)

variable {i : Input} {d n m p N : Nat} {s : PrizeFlow.State Population}
  {test : PrizeFlow.Test}

theorem limit_le (h : m ≤ N) : limit m ≤ limit N :=
  Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add h h) (Nat.succ_le_succ h)) h

theorem pad_vertices (h : i.G.n ≤ N) : i.G.n+1 ≤ 2^padding N :=
  Nat.le_trans (by unfold padding;omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n := padding N)))

theorem pad_time (N : Nat) : limit N ≤ 2^padding N :=
  Nat.le_trans (by unfold padding;omega) (Nat.le_of_lt (Nat.lt_two_pow_self (n := padding N)))

theorem loop_fit (oracle : Oracle test i) (bound : i.G.n+1 ≤ 2^p)
    (len : s.data.bands.length + m ≤ 2^p)
    (ok : Valid i s) (ready : Ready test i s) (fit : StateFit i d n s) :
    let t := (loop i (strategy test) m s).1
    t.data.bands.length ≤ s.data.bands.length + m ∧ Ready test i t ∧ Valid i t ∧
    ∃ f, StateFit i f (n + incrementBits p * m) t := by
  induction m generalizing s d n with
  | zero => exact ⟨Nat.le_refl _,ready,ok,d,fit⟩
  | succ m ih =>
    rw [loop]
    cases hit : event i (strategy test) s with
    | none =>
      exact ⟨Nat.le_add_right _ _,ready,ok,d,fit.mono (Nat.le_add_right _ _)⟩
    | some e =>
      obtain ⟨growth,f,next⟩ := fit.step (by omega) bound oracle ready ok hit
      obtain ⟨l,r,v,b,final⟩ := ih (d := f) (n := n+incrementBits p) (by omega)
        (ok.step hit).1 (ready.step oracle ok hit) next
      rw [Nat.mul_succ,show n+(incrementBits p*m+incrementBits p) =
        n+incrementBits p+incrementBits p*m by omega]
      exact ⟨Nat.le_trans l (by omega),r,v,b,final⟩

def snapshot (i : Input) (test : PrizeFlow.Test) (m : Nat) :=
  (loop i (strategy test) m (PrizeFlow.initial i (strategy test))).1

theorem execution_fit (src : Source N i) (price : Small (priceBits N) i.price)
    (oracle : Oracle test i) (cap : m ≤ limit i.G.n) :
    let t := snapshot i test m
    t.data.bands.length ≤ limit N ∧ Ready test i t ∧ Valid i t ∧
    ∃ f, StateFit i f (ledgerBits N) t := by
  have le := Nat.le_trans cap (limit_le src.vertices)
  obtain ⟨d,pos,width,cost,prize⟩ := init_scale src price
  have start := state_start test pos width cost prize
  have empty : (PrizeFlow.initial i (strategy test)).data.bands.length = 0 := rfl
  obtain ⟨l,r,v,b,fit⟩ := loop_fit oracle (pad_vertices src.vertices)
    (m := m) (by rw [empty,Nat.zero_add];exact Nat.le_trans le (pad_time N))
    (initial_valid i _) (initial_ready i test) start
  rw [empty,Nat.zero_add] at l
  exact ⟨Nat.le_trans l le,r,v,b,fit.mono
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _)⟩

theorem execution_accounts (src : Source N i) (price : Small (priceBits N) i.price)
    (oracle : Oracle test i) (cap : m ≤ limit i.G.n) :
    let t := snapshot i test m
    ∃ d, 0 < d ∧ d ≤ 2^accountBits N ∧ t.data.rows.length ≤ N+1 ∧
      ∀ w ∈ t.data.rows, ∀ v,
        On d (accountBits N) (w.item.prior v) ∧ On d (accountBits N) (w.item.labels v) ∧
        On d (accountBits N) (account i t.budget.cash w.item v) := by
  obtain ⟨length,ready,_,d,fit⟩ := execution_fit src price oracle cap
  have le : ledgerBits N ≤ accountBits N := by unfold accountBits;omega
  have pad := Nat.le_trans length (pad_time N)
  refine ⟨d,fit.pos,Nat.le_trans fit.bound (Nat.pow_le_pow_right (by decide) le),
    Nat.le_trans ready.ok.size (Nat.succ_le_succ src.vertices),?_⟩
  intro w hw v
  have aligned := ready.ok.aligned _ hw
  exact ⟨(fit.prior _ hw _).mono le,(fit.labels pad aligned _).mono (Nat.le_succ _),
    fit.account pad aligned v⟩

end KMST.Bit
