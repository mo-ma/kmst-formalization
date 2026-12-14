import KMST.PrizeFlow.Population

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth Support

def retain (i : Input) (s : Cash) (xs : List Nat) :=
  xs.filter (fun v => decide (s.color v ∈ team i s))

def addBand (s : Cash) (d : Rat) (bs : List Band) :=
  if 0 < d then bs ++ [⟨d,s,s⟩] else bs

def pass (i : Input) (s : Cash) (d : Rat) (r : Row) : Row where
  frames := if 0 < d then r.frames ++ [⟨⟨d,s,s⟩,r.reps⟩] else r.frames
  reps := retain i (PrizeFlow.spend s d) r.reps
  prior := if 0 < d then r.labels else r.prior

def wait (i : Input) (s : Cash) (d : Rat) (p : Population) : Population :=
  {p with bands := addBand s d p.bands, rows := push (pass i s d) p.rows}

variable {i : Input} {s shadow : Cash} {d : Rat} {r : Row} {p : Population}
  {a : Budget} {bs : List Band} {xs : List Nat} {v : Nat}

theorem Regular.after_subset (ok : Regular i s) (d : Rat) :
    team i (PrizeFlow.spend s d) ⊆ team i s := by
  intro v hv
  rcases List.mem_cons.mp hv with rfl|hv
  · exact List.mem_cons_self
  obtain ⟨mem,h⟩ := List.mem_filter.mp hv
  have pos : 0 < (PrizeFlow.spend s d).funds v := of_decide_eq_true h
  apply List.mem_cons_of_mem
  refine List.mem_filter.mpr ⟨mem,decide_eq_true ?_⟩
  have := ok.nn _ mem
  simp only [PrizeFlow.spend] at pos
  split at pos <;> grind

theorem Team.after (h : Team i s xs) (time : Affordable i s d) :
    Team i (PrizeFlow.spend s d) (retain i (PrizeFlow.spend s d) xs) := by
  have ok := h.reg.spend time
  refine ⟨ok,List.Subset.trans List.filter_sublist.subset h.sub,?_,?_⟩
  · refine List.mem_filter.mpr ⟨h.root,decide_eq_true ?_⟩
    rw [ok.rooted];exact List.mem_cons_self
  let Y := team i (PrizeFlow.spend s d)
  have perm := h.perm.filter (fun v => decide (v ∈ Y))
  rw [List.filter_map] at perm
  apply perm.trans
  have sub := h.reg.after_subset d
  apply same_perm (h.reg.team_nd.sublist List.filter_sublist) ok.team_nd
  intro u
  simp only [List.mem_filter,decide_eq_true_eq]
  exact ⟨And.right,fun hu => ⟨sub hu,hu⟩⟩

theorem Team.after_amount (h : Team i s xs) (time : Affordable i s d) (v : Nat)
    (no : v ≠ i.root) :
    (if v ∈ xs then d else 0) + balance (PrizeFlow.spend s d) (retain i (PrizeFlow.spend s d) xs) v =
      balance s xs v := by
  by_cases hv : v ∈ xs
  · have mem := h.sub hv
    have alive : s.color v ∈ team i s := h.active.mpr ⟨_,hv,rfl⟩
    have c := h.reg.index _ mem
    have diff : s.color v ≠ i.root := by
      intro eq;exact no (h.unique hv h.root (eq.trans h.reg.rooted.symm))
    have pos := ((team_iff c).mp alive).resolve_left diff
    have eq : (PrizeFlow.spend s d).funds (s.color v) = s.funds (s.color v) - d := if_pos pos
    have le := (h.reg.spend time).nn _ c
    have iff : v ∈ retain i (PrizeFlow.spend s d) xs ↔ 0 < (PrizeFlow.spend s d).funds (s.color v) := by
      simp only [retain,List.mem_filter,hv,true_and,decide_eq_true_eq]
      change s.color v ∈ team i (PrizeFlow.spend s d) ↔ _
      rw [team_iff c,or_iff_right diff]
    rw [if_pos hv,balance,balance,if_pos hv]
    change d + (if v ∈ _ then (PrizeFlow.spend s d).funds (s.color v) else 0) = _
    grind
  · simp [balance,retain,hv,Rat.zero_add]

theorem pass_time (i : Input) (s : Cash) (r : Row) (nn : 0 ≤ d) (u : Nat) :
    (pass i s d r).time u = r.time u + if u ∈ r.reps then d else 0 := by
  rw [Row.time,pass];dsimp only
  split
  · rw [total_append,total,total,Rat.add_zero];rfl
  · unfold Row.time;grind

theorem Aligned.pass_account (h : Aligned i s bs r) (time : Affordable i s d) :
    PrizeFlow.account i (PrizeFlow.spend s d) (pass i s d r) = PrizeFlow.account i s r := by
  funext v
  rw [PrizeFlow.account,PrizeFlow.account,History.exclude,History.exclude,pass_time _ _ _ time.1]
  split
  · rfl
  · rename_i no
    rw [Rat.add_assoc]
    exact congrArg (_ + ·) (h.now.after_amount time _ no)

theorem Aligned.waiting (h : Aligned i s bs r) (time : Affordable i s d) :
    Aligned i (spend s d) (addBand s d bs) (pass i s d r) := by
  have sub : (pass i s d r).reps ⊆ r.reps := List.filter_sublist.subset
  refine ⟨h.now.after time,?_,?_,?_,?_⟩
  · simp only [pass]
    split
    · exact List.forall_mem_append.mpr ⟨h.past,List.forall_mem_cons.mpr ⟨h.now,by simp⟩⟩
    · exact h.past
  · by_cases pos : 0 < d <;> simp [pass,addBand,pos,h.bands]
  · simp only [pass]
    split
    · exact List.pairwise_append.mpr ⟨h.order,by simp,by
        intro x hx y hy
        rw [List.mem_singleton] at hy;subst y;exact h.persist x hx⟩
    · exact h.order
  · have prior : ∀ x ∈ r.frames, (pass i s d r).reps ⊆ x.reps :=
      fun x hx => List.Subset.trans sub (h.persist x hx)
    intro x hx
    simp only [pass] at hx
    split at hx
    · rcases List.mem_append.mp hx with old|last
      · exact prior _ old
      · rw [List.mem_singleton] at last;subst x;exact sub
    · exact prior _ hx

theorem Chain.waiting (h : Chain i s shadow bs) (ok : Regular i s) (d : Rat) :
    Chain i (spend s d) shadow (addBand s d bs) := by
  unfold addBand
  split
  · rename_i pos
    refine ⟨List.forall_mem_append.mpr ⟨h.regular,List.forall_mem_cons.mpr ⟨ok,by simp⟩⟩,
      List.forall_mem_append.mpr ⟨h.pos,List.forall_mem_cons.mpr ⟨pos,by simp⟩⟩,
      List.pairwise_append.mpr ⟨h.forward,by simp,?_⟩,
      List.forall_mem_append.mpr ⟨h.past,List.forall_mem_cons.mpr ⟨Coarser.refl _,by simp⟩⟩,
      List.forall_mem_append.mpr ⟨h.joins,List.forall_mem_cons.mpr ⟨h.follows,by simp⟩⟩,h.follows⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy;subst y;exact h.past _ hx
  · exact ⟨h.regular,h.pos,h.forward,h.past,h.joins,h.follows⟩

theorem Coherent.waiting (h : Coherent i a shadow p) (ok : Regular i a.cash)
    (time : Affordable i a.cash d) :
    Coherent i (a.advance i d) shadow (wait i a.cash d p) := by
  refine ⟨h.chain.waiting ok _,?_,?_,?_⟩
  · simpa only [wait,push,List.length_map] using h.size
  · intro w hw
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hw
    exact (h.aligned y hy).waiting time
  · intro us nd sub
    apply (h.books us nd sub).same (h.law.push _)
    apply push_avg
    intro w hw
    change total (account i (spend a.cash d) (pass i a.cash d w.item)) us = _
    rw [(h.aligned w hw).pass_account time]
    rfl

end KMST.PrizeFlow
