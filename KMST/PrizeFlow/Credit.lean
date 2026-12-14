import KMST.PrizeFlow.Removed

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth

def missed (i : Input) (p : Population) (S : Nat → Bool) : Growth.Test := fun c =>
  nonroot i c && !(trim i p).vertices.any c.side && S c.owner

def credit (i : Input) (p : Population) (S : Nat → Bool) :=
  mass (finalTrace i p.bands) (missed i p S) - net i p (region i S)

variable {i : Input} {a : Budget} {p : Population} {s shadow : Cash} {bs : List Band}
  {A B : Nat → Bool} {c : Site} {t : Trace}

theorem split_sum {α : Type} {xs : List α} {f g h : α → Rat}
    (eq : ∀ x ∈ xs, f x = g x + h x) : total f xs = total g xs + total h xs :=
  (total_congr eq).trans (total_add _ _ _)

theorem credit_add (i : Input) (p : Population) (dis : Closure.Apart A B) :
    credit i p (fun v => A v || B v) = credit i p A + credit i p B := by
  let C := fun v => A v || B v
  have pay : mass (finalTrace i p.bands) (missed i p C) =
      mass (finalTrace i p.bands) (missed i p A) + mass (finalTrace i p.bands) (missed i p B) := by
    apply split_sum
    intro x _
    have := dis x.1.owner
    simp only [term,missed,C,Bool.and_eq_true,Bool.or_eq_true]
    grind
  have sum : total (prize i) (region i C) =
      total (prize i) (region i A) + total (prize i) (region i B) := by
    simp only [region,filter_total]
    apply split_sum
    intro v _
    have := dis v
    simp only [C,Bool.or_eq_true];grind
  have drops : dues p (region i C) = dues p (region i A) + dues p (region i B) := by
    apply split_sum
    intro o _
    have := dis o.endpoints.seed
    simp only [region,C,List.mem_filter,Bool.or_eq_true]
    grind
  change credit i p C = _
  unfold credit net
  rw [pay,sum,drops];grind

theorem credit_base (i : Input) (p : Population) : 0 ≤ credit i p (Closure.cup []) := by
  have zero : mass (finalTrace i p.bands) (missed i p (Closure.cup [])) = 0 :=
    total_zero (by intro x _;simp [term,missed,Closure.cup])
  have none : region i (Closure.cup []) = [] := by simp [region,Closure.cup]
  have off : dues p [] = 0 := total_zero (by intro o _;simp)
  rw [credit,zero,net,none,off,total];grind

theorem Chain.trace (ch : Chain i s shadow bs) :
    Nonneg (finalTrace i bs) ∧ ∀ x ∈ finalTrace i bs, x.1.owner ∈ i.vertices := by
  suffices aux : ∀ ds, ds ⊆ bs → ∀ x ∈ finalTrace i ds, 0 ≤ x.2 ∧ x.1.owner ∈ i.vertices from
    ⟨fun _ h => (aux _ (List.Subset.refl _) _ h).1,fun _ h => (aux _ (List.Subset.refl _) _ h).2⟩
  intro ds sub
  induction ds with
  | nil => simp [finalTrace]
  | cons x ds ih =>
    obtain ⟨hx,tail⟩ := List.cons_subset.mp sub
    intro y hy
    rw [finalTrace] at hy
    rcases List.mem_append.mp hy with hy|hy
    · obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hy
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
      exact ⟨show 0 ≤ x.width by have := ch.pos x hx;grind,((ch.regular _ hx).team_mem hv).1⟩
    · exact ih tail _ hy

theorem Settled.credit (h : Settled i a p) (ch : Chain i a.cash shadow p.bands)
    (sub : (trim i p).vertices ⊆ i.vertices) :
    0 ≤ PrizeFlow.credit i p (Closure.cup (removed i p)) := by
  apply Closure.union_nonneg _ (credit_base i p) (credit_add i p)
    (ch.laminar.sublist List.filter_sublist.subset)
  intro c hc
  obtain ⟨mem,away⟩ := removed_iff.mp hc
  obtain ⟨x,hx,idle⟩ := List.mem_flatMap.mp mem
  have saved : net i p (region i c.side) ≤ integrate i p.bands (wholly i (region i c.side)) :=
    h.saved _ hx _ idle
  rw [← mass_integral] at saved
  have le : mass (finalTrace i p.bands) (wholly i (region i c.side)) ≤
      mass (finalTrace i p.bands) (missed i p c.side) := by
    apply mass_mono ch.trace.1
    intro y _ hy
    obtain ⟨active,own,all⟩ := wholly_iff.mp hy
    have no : (trim i p).vertices.any y.1.side = false := by
      apply List.any_eq_false.mpr
      intro u hu
      intro yes
      have := (List.mem_filter.mp (all u (sub hu) yes)).2
      rw [away _ hu] at this;contradiction
    simp [missed,no,active,(List.mem_filter.mp own).2]
  unfold PrizeFlow.credit;grind

theorem Record.net_split (h : Record i a p) (done : Complete i a.cash) :
    net i p i.vertices = net i p (trim i p).vertices + net i p (region i (Closure.cup (removed i p))) := by
  let vs := (trim i p).vertices
  let S := Closure.cup (removed i p)
  have prune := h.pruning done
  have eq : i.vertices.filter (Closure.mark vs) = vs := by
    have tmp := prune.vertices.filter (Closure.mark vs)
    have id : vs.filter (Closure.mark vs) = vs :=
      List.filter_eq_self.mpr (fun _ hv => Closure.mark_mem.mpr hv)
    change (vs.filter _).Sublist (i.vertices.filter _) at tmp
    rw [id] at tmp
    exact (tmp.eq_of_length (Nat.le_antisymm tmp.length_le
      (length_subset (List.nodup_range.sublist List.filter_sublist)
        (fun _ hv => Closure.mark_mem.mp (List.mem_filter.mp hv).2)))).symm
  have prizeSum : total (prize i) i.vertices =
      total (prize i) vs + total (prize i) (region i S) := by
    have same : total (prize i) vs =
        total (fun v => if Closure.mark vs v then prize i v else 0) i.vertices :=
      (congrArg (total (prize i)) eq.symm).trans (filter_total _ _ _)
    rw [same,region,filter_total]
    apply split_sum
    intro u hu
    have off : S u = true ↔ u ∉ vs := h.off done hu
    simp only [Closure.mark_mem,off];grind
  have drops : dues p i.vertices = dues p vs + dues p (region i S) := by
    apply split_sum
    intro o ho
    have hv := (h.good _ ho).1 List.mem_cons_self
    have off : S o.endpoints.seed = true ↔ o.endpoints.seed ∉ vs := h.off done hv
    simp only [region,List.mem_filter,hv,off,true_and,if_true];grind
  change net i p i.vertices = net i p vs + net i p (region i S)
  unfold net;rw [prizeSum,drops];grind

theorem Record.kept (h : Record i a p) (done : Complete i a.cash)
    (ch : Chain i a.cash shadow p.bands) (ok : Budget.Sound i (prize i) explicit.beta a)
    (settled : Settled i a p) :
    integrate i p.bands (meets i (trim i p).vertices) ≤
      total (prize i) (trim i p).vertices - a.locked -
        (1-explicit.beta) * dues p (trim i p).vertices := by
  let vs := (trim i p).vertices
  let S := Closure.cup (removed i p)
  have sub : vs ⊆ i.vertices := (h.pruning done).vertices.subset
  have eq : integrate i p.bands (meets i i.vertices) =
      integrate i p.bands (meets i vs) + mass (finalTrace i p.bands) (missed i p S) := by
    rw [← mass_integral,← mass_integral]
    apply split_sum
    intro y hy
    have mem := ch.trace.2 y hy
    have yes : i.vertices.any y.1.side = true := List.any_eq_true.mpr ⟨_,mem,y.1.own⟩
    have hit : vs.any y.1.side = false → S y.1.owner = true := by
      intro no
      exact (h.off done mem).mpr (fun kept =>
        Bool.false_ne_true (no.symm.trans (List.any_eq_true.mpr ⟨_,kept,y.1.own⟩)))
    change term (meets i i.vertices) y = term (meets i vs) y +
      (if nonroot i y.1 && !(vs.any y.1.side) && S y.1.owner then y.2 else 0)
    simp only [term,meets,yes,Bool.and_true,Bool.and_eq_true,Bool.not_eq_true']
    grind
  have saved := settled.credit ch sub
  have all := settled.toBalance.all ok done
  rw [h.net_split done,eq] at all
  unfold credit at saved
  unfold net at *
  unfold vs S at *
  grind

end KMST.PrizeFlow
