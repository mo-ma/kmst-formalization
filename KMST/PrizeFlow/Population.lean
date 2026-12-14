import KMST.PrizeFlow.Rebuild

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth Support

structure Population where
  bands : List Band
  rows : List (Weight Row)
  edges : List Edge
  deals : List Offer

def openRows (i : Input) : Population :=
  ⟨[],pureRow ⟨[],team i (start (prize i)),fun _ => 0⟩,[],[]⟩

def purchase (i : Input) (s : Cash) (pop : Population) (o : Offer) : Population where
  bands := pop.bands.map (Band.join i o.endpoints)
  rows := History.reassign i.G.n (operation i s o.endpoints) (revise i s o.endpoints)
    (account i (merge i s o.endpoints (explicit.beta*o.drop))) explicit.beta pop.rows
  edges := pop.edges
  deals := o :: pop.deals

structure Coherent (i : Input) (a : Budget) (shadow : Cash) (p : Population) : Prop where
  chain : Chain i a.cash shadow p.bands
  size : p.rows.length ≤ i.G.n+1
  aligned : ∀ w ∈ p.rows, Aligned i a.cash p.bands w.item
  books : ∀ us : List Nat, us.Nodup → us ⊆ i.vertices →
    Book explicit (total (prize i) us) a.locked (a.drops us) p.rows (onSet (account i a.cash) us)

variable {i : Input} {a : Budget} {shadow : Cash} {p : Population} {o : Offer}

theorem beta_pos : 0 < explicit.beta := by have := parameters_valid.alphaHi;unfold Parameters.beta;grind

theorem Coherent.law (ok : Coherent i a shadow p) : Law p.rows :=
  (ok.books [] (by simp) (by simp)).law

theorem initial_coherent (i : Input) :
    Coherent i (Budget.beginWith (prize i)) (start (fun _ => 0)) (openRows i) := by
  have reg : Regular i (start (prize i)) := regular_start (prize_root _) (fun _ _ => prize_nn _ _)
  refine ⟨⟨by simp [openRows],by simp [openRows],.nil,by simp [openRows],
      by simp [openRows],fun _ _ h => h⟩,by simp [openRows,pureRow],?_,?_⟩
  · intro w hw
    simp only [openRows,pureRow,List.mem_singleton] at hw
    subst w
    exact ⟨reg.team_self,by simp,rfl,.nil,by simp⟩
  · intro us nd sub
    let r : Row := ⟨[],team i (start (prize i)),fun _ => 0⟩
    have eq : onSet (account i (start (prize i))) us r = total (prize i) us := by
      apply total_congr
      intro v hv
      have mem : v ∈ r.reps ↔ v = i.root ∨ 0 < prize i v := team_iff (s := start (prize i)) (sub hv)
      have nn := prize_nn i v
      have zero := prize_root i
      change (if v = i.root then 0 else (0:Rat) +
        (if v ∈ r.reps then prize i v else 0)) = _
      grind
    rw [← eq]
    exact Book.start explicit r (onSet (account i (start (prize i))) us)

theorem Coherent.legal (ok : Coherent i a shadow p)
    (active : Joined i p.bands o.endpoints) (pos : 0 < o.drop)
    (price : o.drop = D i p.bands o.endpoints) :
    ∀ w ∈ p.rows, (operation i a.cash o.endpoints w.item).Legal :=
  fun _ h => (ok.aligned _ h).legal ok.chain active (price ▸ pos)

theorem Coherent.purchase_spec (ok : Coherent i a shadow p) (reg : Regular i a.cash)
    (old : Regular i shadow) (valid : o.endpoints.valid i) (active : Joined i p.bands o.endpoints)
    (pos : 0 < o.drop) (price : o.drop = D i p.bands o.endpoints) :
    let q := purchase i a.cash p o
    let t := a.add i o.endpoints explicit.beta o.drop
    Coherent i t (merge i shadow o.endpoints 0) q ∧
      (branch (History.extend (operation i a.cash o.endpoints)
        (revise i a.cash o.endpoints) explicit.beta) p.rows).length ≤ p.rows.length*i.G.n ∧
      ∀ y ∈ q.rows, ∃ w ∈ p.rows, ∃ c ∈ (operation i a.cash o.endpoints w.item).children explicit.beta,
        y.item = revise i a.cash o.endpoints w.item c.item := by
  intro q t
  let E := o.endpoints
  let op := operation i a.cash E
  let out := revise i a.cash E
  have hi := parameters_valid.beta_bounds.2
  have legal := ok.legal active pos price
  have same (w : Weight Row) (hw : w ∈ p.rows) (c : Weight Nat)
      (hc : c ∈ (op w.item).children explicit.beta) :
      account i t.cash (out w.item c.item) = (op w.item).account explicit.beta c.item := by
    unfold t;rw [price]
    exact (ok.aligned w hw).account ok.chain (legal w hw)
      (((legal w hw).law beta_pos hi).2.2 _ hc) _
  have run (us : List Nat) (nd : us.Nodup) (sub : us ⊆ i.vertices) :
      Book explicit (total (prize i) us) t.locked (t.drops us) q.rows (onSet (account i t.cash) us) ∧
      q.rows.length ≤ i.G.n+1 ∧
      (branch (History.extend op out explicit.beta) p.rows).length ≤ p.rows.length*i.G.n ∧
      ∀ y ∈ q.rows, ∃ w ∈ p.rows, ∃ c ∈ (op w.item).children explicit.beta,
        y.item = out w.item c.item := by
    have book : Book explicit (total (prize i) us) a.locked (a.drops us) p.rows
        (fun r => total (op r).oldAccount us) := by
      simp only [op,old_account]
      exact ok.books us nd sub
    have charges (w : Weight Row) (hw : w ∈ p.rows) :
        (op w.item).freeze explicit.beta = frozen i a.cash E (explicit.beta*o.drop) ∧
        ∃ touch : Bool, (if touch then (op w.item).D else 0) =
          (if overlap a.cash E us then o.drop else 0) ∧
          (touch = false → ∀ u ∈ us, u ∉ (op w.item).ids) := by
      have al := ok.aligned w hw
      refine ⟨?_,overlap a.cash E us,?_,?_⟩
      · rw [price];exact al.frozen (legal w hw) _
      · unfold op;rw [al.drop,price]
      · intro no u hu hv
        have hit := (al.id_hit ok.chain (legal w hw) hv).2
        have yes : overlap a.cash E us = true := List.any_eq_true.mpr ⟨_,hu,hit⟩
        exact Bool.false_ne_true (no.symm.trans yes)
    have result := History.reassign_spec (n := i.G.n) book beta_pos hi nd sub legal
      (fun _ _ => rfl) same charges
    have eq : t.drops us = a.drops us + (if overlap a.cash E us then o.drop else 0) := by
      rw [show t = a.add i E explicit.beta o.drop from rfl,Budget.drops_add,Rat.add_comm]
    rw [eq];exact result
  obtain ⟨_,len,work,survive⟩ := run [] (by simp) (by simp)
  refine ⟨⟨ok.chain.revise reg old valid _,len,?_,fun us nd sub => (run us nd sub).1⟩,
    work,survive⟩
  intro y hy
  obtain ⟨w,hw,c,hc,eq⟩ := survive y hy
  rw [eq]
  unfold t;rw [price]
  exact (ok.aligned w hw).revise ok.chain valid (legal w hw) beta_pos hi hc

end KMST.PrizeFlow
