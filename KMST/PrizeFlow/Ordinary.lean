import KMST.PrizeFlow.Advance

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth Support

def voters (i : Input) (s : Cash) (E : Set) (xs : List Nat) :=
  (xs.filter (hit s E)).filter (fun u => u != i.root)

def ballot (i : Input) (s : Cash) (E : Set) (r : Row) : History.Pool :=
  let ys := voters i s E r.reps
  ⟨ys,balance s ys,reaches i s E⟩

def unchanged (i : Input) (s : Cash) (E : Set) (r : Row) :=
  History.exclude i.root (fun v => r.time v + balance s (keep s E r.reps) v)

def elect (i : Input) (s : Cash) (E : Set) (r : Row) (o : Option Nat) :=
  {r with reps := survivors i s E 0 r.reps (o.getD i.root)}

def cast (i : Input) (s : Cash) (E : Set) (r : Row) :=
  push (elect i s E r) (ballot i s E r).draw

variable {i : Input} {s : Cash} {bs : List Band} {r : Row} {E : Set}
  {v : Nat} {d : Weight (Option Nat)}

theorem voter_iff {xs : List Nat} :
    v ∈ voters i s E xs ↔ v ∈ xs ∧ hit s E v = true ∧ v ≠ i.root := by
  simp [voters,and_comm]

theorem voters_nd (h : Aligned i s bs r) (E : Set) : (voters i s E r.reps).Nodup :=
  h.now.distinct.sublist (List.filter_sublist.trans List.filter_sublist)

theorem ballot_legal (h : Aligned i s bs r) (E : Set) : (ballot i s E r).Legal := by
  refine ⟨voters_nd h _,?_,fun _ no => if_neg no⟩
  intro u hu
  change u ∈ voters i s E r.reps at hu
  obtain ⟨mem,_,ne⟩ := voter_iff.mp hu
  have diff : s.color u ≠ i.root :=
    fun eq => ne (h.now.unique mem h.now.root (eq.trans h.now.reg.rooted.symm))
  have hc := (h.now.active (u := u)).mpr ⟨_,mem,rfl⟩
  change 0 < balance s (voters i s E r.reps) u
  rw [balance,if_pos hu]
  exact ((team_iff (h.now.reg.team_mem hc).1).mp hc).resolve_left diff

theorem ballot_amount (h : Aligned i s bs r) (E : Set) :
    (ballot i s E r).amount = pool i s E 0 := by
  let ys := voters i s E r.reps
  have eq : (ballot i s E r).amount = total (fun v => s.funds (s.color v)) ys :=
    balance_sum s (voters_nd h E) (voters_nd h E) (List.Subset.refl _)
  rw [eq,pool,Rat.add_zero,← h.now.funds E]
  unfold ys voters
  rw [filter_total]
  apply total_congr
  intro u _
  by_cases e : u = i.root
  · subst u;simp [h.now.reg.rooted,h.now.reg.empty]
  · simp [e]

theorem ballot_frozen (h : Aligned i s bs r) (E : Set) :
    (ballot i s E r).frozen = frozen i s E 0 := by
  rw [History.Pool.frozen,ballot_amount h];rfl

theorem before_election (i : Input) (s : Cash) (r : Row) (E : Set) :
    account i s r = fun v => unchanged i s E r v + (ballot i s E r).funds v := by
  funext v
  by_cases eq : v = i.root
  · subst v;simp [account,unchanged,History.exclude,ballot,balance,voter_iff,Rat.zero_add]
  by_cases mem : v ∈ r.reps <;> cases hit s E v <;>
    simp_all only [account,unchanged,History.exclude,ballot,balance,voter_iff,keep_iff,
      true_and,false_and,ne_eq,not_false_eq_true,if_true,if_false,Rat.add_zero] <;> grind

theorem chosen_spec (h : Aligned i s bs r) (hd : d ∈ (ballot i s E r).draw) :
    let v := d.item.getD i.root
    (live i s E 0 = true → v ∈ r.reps ∧ hit s E v = true) ∧
    (reaches i s E = true → v = i.root) ∧
    (d.item = none → retained i s E 0 = 0) ∧
    (∀ u, d.item = some u → u ≠ i.root ∧ live i s E 0 = true ∧
      retained i s E 0 = (ballot i s E r).amount) := by
  have info := (ballot i s E r).drawn _ hd
  cases eq : d.item with
  | none =>
    rw [eq] at info
    have zero : reaches i s E = true ∨ pool i s E 0 = 0 := by
      rw [← ballot_amount h]
      exact info.imp_right (fun e => by rw [History.Pool.amount,e,total])
    have yes : live i s E 0 = true → reaches i s E = true := by unfold live;grind
    exact ⟨fun on => ⟨h.now.root,yes on⟩,fun _ => rfl,
      fun _ => by unfold retained;grind,by simp⟩
  | some u =>
    rw [eq] at info
    obtain ⟨no,mem⟩ := info
    change reaches i s E = false at no
    obtain ⟨hu,hit,ne⟩ := voter_iff.mp mem
    have on := h.now.live_of_hit hu hit (Rat.le_refl (a := 0))
    refine ⟨fun _ => ⟨hu,hit⟩,by simp [no],by simp,?_⟩
    intro v same
    cases same
    exact ⟨ne,on,by rw [retained,no,ballot_amount h];rfl⟩

theorem election_team (h : Aligned i s bs r) (valid : E.valid i)
    (hd : d ∈ (ballot i s E r).draw) :
    Team i (merge i s E 0) (elect i s E r d.item).reps ∧
    (elect i s E r d.item).reps ⊆ r.reps := by
  obtain ⟨liveMem,forced,_⟩ := chosen_spec h hd
  refine ⟨h.now.merge valid Rat.le_refl
    (fun yes => ⟨h.now.sub (liveMem yes).1,(liveMem yes).2⟩) forced,?_⟩
  simp only [elect,survivors]
  have sub : keep s E r.reps ⊆ r.reps := List.filter_sublist.subset
  split
  · exact List.cons_subset.mpr ⟨(liveMem (by assumption)).1,sub⟩
  · exact sub

theorem after_election (h : Aligned i s bs r) (hd : d ∈ (ballot i s E r).draw) :
    account i (merge i s E 0) (elect i s E r d.item) =
      fun v => unchanged i s E r v + (ballot i s E r).pay d.item v := by
  obtain ⟨liveMem,_,zero,yes⟩ := chosen_spec h hd
  have accountEq (u : Nat) : balance (merge i s E 0) (elect i s E r d.item).reps u =
      (ballot i s E r).pay d.item u + balance s (keep s E r.reps) u := by
    by_cases on : live i s E 0 = true
    · simp only [elect,survivors,on,↓reduceIte,h.now.reg.balance_merge (liveMem on).2]
      rw [History.Pool.pay]
      cases eq : d.item with
      | none => simp [zero eq]
      | some v => simp [(yes _ eq).2.2]
    · have no : d.item = none := by
        cases eq : d.item with
        | none => rfl
        | some v => exact False.elim (on (yes _ eq).2.1)
      by_cases mem : u ∈ keep s E r.reps
      · have miss := (keep_iff.mp mem).2
        simp [elect,survivors,on,History.Pool.pay,no,balance,mem,merge,miss,
          h.now.reg.hit_color,Rat.zero_add]
      · simp [elect,survivors,on,History.Pool.pay,no,balance,mem,Rat.zero_add]
  funext u
  have time : (elect i s E r d.item).time u = r.time u := rfl
  rw [account,unchanged,History.exclude,History.exclude,time,accountEq]
  have no : d.item ≠ some i.root := fun eq => (yes _ eq).1 rfl
  rw [History.Pool.pay]
  grind

theorem cast_spec (h : Aligned i s bs r) (valid : E.valid i) :
    Law (cast i s E r) ∧
    (∀ w ∈ cast i s E r, Aligned i (merge i s E 0) bs w.item ∧
      w.item.frames = r.frames ∧ w.item.reps ⊆ r.reps ∧ w.item.prior = r.prior) ∧
    ∀ us : List Nat, us.Nodup →
      total (account i s r) us - avg (cast i s E r) (onSet (account i (merge i s E 0)) us)
        ≤ frozen i s E 0 := by
  have ok := ballot_legal h E
  refine ⟨ok.law.push _,?_,?_⟩
  · intro w hw
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hw
    obtain ⟨team,sub⟩ := election_team h valid hd
    exact ⟨⟨team,h.past,h.bands,h.order,fun _ hx => List.Subset.trans sub (h.persist _ hx)⟩,rfl,sub,rfl⟩
  · intro us nd
    have bound := ok.account (unchanged i s E r) nd
    rw [ballot_frozen h] at bound
    rw [before_election i s r E]
    have eq := push_avg (xs := (ballot i s E r).draw) (elect i s E r)
      (onSet (account i (merge i s E 0)) us)
      (onSet (fun o v => unchanged i s E r v + (ballot i s E r).pay o v) us)
      (by intro d hd;unfold onSet;rw [after_election h hd])
    rw [cast,eq]
    exact bound

end KMST.PrizeFlow
