import KMST.Bit.Update

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.Bit
open Poly

def poolBits (N : Nat) := ledgerBits N + padding N + 2
def childBits (N : Nat) :=
  poolBits N + (poolBits N + padding N) +
    allocStep (rowBits (ledgerBits N) (padding N)) * N

def branchLimit (N : Nat) := (N+1)^2
def addBits (N : Nat) := updateBits (childBits N) (accountBits N) (branchLimit N) (N+1)
def probabilityBits (N : Nat) := addBits N * PrizeFlow.limit N

theorem pool_poly : Poly poolBits := (ledger_poly.add pad_poly).add (fixed 2)
theorem child_poly : Poly childBits := by
  have r : Poly (fun n => rowBits (ledgerBits n) (padding n)) :=
    (((((ledger_poly.add pad_poly).add (fixed 1)).add pad_poly).add (fixed (storage explicit.beta))).add
      (fixed 1)).add (fixed 1)
  have a : Poly (fun n => allocStep (rowBits (ledgerBits n) (padding n))) :=
    ((((r.add (fixed 1)).add r).add r).add (fixed 1))
  exact (pool_poly.add (pool_poly.add pad_poly)).add (a.mul input)

theorem limit_branch_poly : Poly branchLimit := (input.add (fixed 1)).pow 2

theorem add_poly : Poly addBits := by
  let v := input.add (fixed 1)
  let l := limit_branch_poly
  let b := l.mul ((fixed 2).mul (child_poly.add (fixed 1)))
  let m := account_poly
  let t := (((m.add l).mul v).add m)
  let dir := (((t.add l).add t).add (fixed 1)).mul v
  exact b.add (((dir.add dir).add (fixed 1)).mul l)

theorem probability_poly : Poly probabilityBits := add_poly.mul limit_poly

open Growth PrizeFlow Support

variable {s t : PrizeFlow.State Population} {i : Input} {N d n : Nat}
  {bs : List Band} {r : Row} {cash : Cash} {E : PrizeFlow.Set}

theorem band_length (al : Aligned i cash bs r) : r.frames.length = bs.length := by
  rw [← al.bands,List.length_map]

theorem voters_length (al : Aligned i cash bs r) (E : PrizeFlow.Set) :
    (voters i cash E r.reps).length ≤ i.G.n := by
  have h := length_subset (voters_nd al E) (ys := i.vertices)
    (fun _ hv => al.now.sub (voter_iff.mp hv).1)
  rw [Input.vertices,List.length_range] at h;exact h

theorem cast_size (al : Aligned i cash bs r) (E : PrizeFlow.Set) :
    (cast i cash E r).length ≤ i.G.n+1 := by
  have le := voters_length al E
  rw [PrizeFlow.cast,push,List.length_map,History.Pool.draw]
  split
  · exact Nat.succ_le_succ (Nat.zero_le _)
  · rw [List.length_map];exact Nat.le_trans le (Nat.le_succ _)

theorem cast_bits (al : Aligned i cash bs r) (E : PrizeFlow.Set)
    (hn : i.G.n ≤ N) (pos : 0 < d) (cap : d ≤ 2^poolBits N)
    (funds : Funds d (poolBits N) cash) :
    ∀ c ∈ cast i cash E r, Small (childBits N) c.mass := by
  have pal : (ballot i cash E r).incoming.length ≤ 2^padding N :=
    Nat.le_trans (voters_length al E) (Nat.le_trans (Nat.le_succ _) (pad_vertices hn))
  have got (v : Nat) : On d (poolBits N) ((ballot i cash E r).funds v) := by
    simp only [ballot,balance]
    split
    · exact funds _
    · exact .zero _ _
  intro c hc
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hc
  exact (pool_bits pal pos cap got _ hu).mono (Nat.le_add_right _ _)

theorem operation_bits (fit : StateFit i d (ledgerBits N) s) (hn : i.G.n ≤ N)
    (al : Aligned i s.budget.cash s.data.bands r) (len : s.data.bands.length ≤ limit N)
    (legal : (operation i s.budget.cash E r).Legal) :
    ∀ c ∈ (operation i s.budget.cash E r).children explicit.beta, Small (childBits N) c.mass := by
  let op := operation i s.budget.cash E r
  have past : op.past.length ≤ 2^padding N := by
    rw [show op.past = r.frames.map (Frame.stage E) from rfl,List.length_map,band_length al]
    exact Nat.le_trans len (pad_time _)
  have cap : op.n ≤ 2^padding N := Nat.le_trans (Nat.le_succ _) (pad_vertices hn)
  have costs (x : History.Stage) (hx : x ∈ op.past) : On d (ledgerBits N) x.width := by
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact (fit.bands _ (al.mem ha)).1
  have funds (v : Nat) : On d (ledgerBits N) (op.funds v) := by
    simp only [op,operation,balance]
    split
    · exact fit.budget.funds _
    · exact .zero _ _
  intro c hc
  exact (children_bits legal fit.pos fit.bound past cap costs funds c hc).mono
    (Nat.le_trans (Nat.mul_le_mul_left _ hn) (Nat.le_add_left _ _))

theorem after_branch {xs : List (Weight Row)} {draw : Row → List (Weight Row)}
    (hn : i.G.n ≤ N) (old : Masses n xs) (length : xs.length ≤ i.G.n+1) (law : Law xs)
    (fit : StateFit i d (ledgerBits N) t) (len : t.data.bands.length ≤ limit N)
    (facts : ∀ w ∈ xs, Law (draw w.item) ∧ (draw w.item).length ≤ i.G.n+1 ∧
      ∀ y ∈ draw w.item, Small (childBits N) y.mass ∧
        Aligned i t.budget.cash t.data.bands y.item) :
    Masses (n + addBits N) (update i.vertices (account i t.budget.cash) draw xs) := by
  have le : (branch draw xs).length ≤ branchLimit N := by
    apply Nat.le_trans (branch_size (n := i.G.n+1) (fun _ hw => (facts _ hw).2.1))
    rw [branchLimit,Nat.pow_two]
    exact Nat.mul_le_mul (Nat.le_trans length (Nat.succ_le_succ hn)) (Nat.succ_le_succ hn)
  have bound : d ≤ 2^accountBits N := Nat.le_trans fit.bound
    (Nat.pow_le_pow_right (by decide) (by unfold accountBits;omega))
  have all (w : Weight Row) (hw : w ∈ xs) (y : Weight Row) (hy : y ∈ draw w.item) (v : Nat) :
      On d (accountBits N) (account i t.budget.cash y.item v) :=
    fit.account (Nat.le_trans len (pad_time N)) ((facts _ hw).2.2 _ hy).2 v
  have bill := update_bits old le (fun _ hw _ hy => ((facts _ hw).2.2 _ hy).1)
    law (fun _ hw => (facts _ hw).1) fit.pos bound i.vertices all
  exact bill.mono (Nat.add_le_add_left
    (update_mono (Nat.succ_le_succ (by rw [Input.vertices,List.length_range];exact hn)) _ _ _) _)

end KMST.Bit
