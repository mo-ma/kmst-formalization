import KMST.Test.Leg

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth

/-! Keep the suffix after the last repeated credit. At the repeated
block itself keep its edges, paying its full cost from the fee. -/
structure Recovery where
  charged : List Nat
  edges : List Edge
  cut : Bool

def recover (seen : List Nat) : List Leg → Recovery
  | [] => ⟨[],[],false⟩
  | a :: as =>
    let r := recover seen as
    if r.cut then r
    else if a.labels.any (fun v => decide (v ∈ seen)) then
      ⟨r.charged,a.edges ++ r.edges,true⟩
    else ⟨a.labels ++ r.charged,a.edges ++ r.edges,false⟩

structure Recovered (q : Scale) (G : Graph) (x y : Nat) (as : List Leg)
    (seen : List Nat) (r : Recovery) : Prop where
  sub : r.charged ⊆ items as
  away : ∀ u ∈ r.charged, u ∉ seen
  input : r.edges ⊆ G.oriented
  labeled : Labeled q G r.charged
  paid : total Edge.weight r.edges ≤ total (Leg.pay q) as +
    reward * total q.h r.charged + (if r.cut then fee q else 0)
  reach : ∀ S : Nat → Bool, (∀ v ∈ seen, S v = true) → (r.cut = false → S x = true) →
    PrizeFlow.Flat r.edges S → S y = true ∧ ∀ v ∈ r.charged, S v = true

variable {q : Scale} {G : Graph} {x y : Nat} {as : List Leg} {seen : List Nat}
  {r : Recovery} {a : Leg}

theorem recover_fresh (miss : ∀ v ∈ items as, v ∉ seen) :
    recover seen as = ⟨items as,pool as,false⟩ := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    have no : a.labels.any (fun v => decide (v ∈ seen)) = false := by
      apply List.any_eq_false.mpr
      intro v hv
      simp [miss v (List.mem_append_left _ hv)]
    rw [recover,ih (fun _ h => miss _ (List.mem_append_right _ h))]
    simp only [Bool.false_eq_true,if_false,no];rfl

private theorem cost_skip {x c w d f : Rat} (paid : c ≤ x+w+f) (nn : 0 ≤ d) :
    c ≤ d+x+w+f := by grind
private theorem cost_repeat {x c w d e f : Rat} (paid : c ≤ x+w+0) (pay : e ≤ d+f) :
    e+c ≤ d+x+w+f := by grind
private theorem cost_fresh {x c w d e b z : Rat} (paid : c ≤ x+b*w+0)
    (pay : d = e-b*z) : e+c ≤ d+x+b*(z+w)+0 := by grind

theorem Recovered.skip (prev : Recovered q G a.dst y as seen r)
    (ok : Legal q G a) (cut : r.cut = true) : Recovered q G a.src y (a :: as) seen r := by
  refine ⟨fun _ h => List.mem_append_right _ (prev.sub h),prev.away,prev.input,prev.labeled,
    cost_skip prev.paid ok.nn,?_⟩
  intro S old _ closed
  exact prev.reach _ old (by simp [cut]) closed

theorem Recovered.repeatBlock (prev : Recovered q G a.dst y as seen r)
    (ok : Legal q G a) (fresh : r.cut = false) {u : Nat} (hu : u ∈ a.labels) (mem : u ∈ seen) :
    Recovered q G a.src y (a :: as) seen ⟨r.charged,a.edges ++ r.edges,true⟩ := by
  refine ⟨fun _ h => List.mem_append_right _ (prev.sub h),prev.away,?_,prev.labeled,?_,?_⟩
  · intro e he
    exact (List.mem_append.mp he).elim (fun h => ok.input h) (fun h => prev.input h)
  · have paid := prev.paid
    rw [if_neg (by simp [fresh] : ¬ r.cut = true)] at paid
    simp only [total_append,total,if_true]
    exact cost_repeat paid ok.cover
  · intro S old _ closed
    obtain ⟨hd,tl⟩ := PrizeFlow.flat_append.mp closed
    obtain ⟨eq,all⟩ := ok.agree S hd
    exact prev.reach S old (fun _ => (eq.symm.trans (all _ hu).symm).trans (old _ mem)) tl

theorem Recovered.takeBlock (prev : Recovered q G a.dst y as seen r)
    (ok : Legal q G a) (fresh : r.cut = false) (miss : ∀ u ∈ a.labels, u ∉ seen)
    (nd : (items (a :: as)).Nodup) :
    Recovered q G a.src y (a :: as) seen ⟨a.labels ++ r.charged,a.edges ++ r.edges,false⟩ := by
  refine ⟨?_,?_,?_,⟨?_,?_⟩,?_,?_⟩
  · intro u hu
    exact (List.mem_append.mp hu).elim (fun h => List.mem_append_left _ h)
      (fun h => List.mem_append_right _ (prev.sub h))
  · intro u hu
    exact (List.mem_append.mp hu).elim (miss u) (prev.away u)
  · intro e he
    exact (List.mem_append.mp he).elim (fun h => ok.input h) (fun h => prev.input h)
  · exact nd_union (show (a.labels ++ items as).Nodup from nd)
      ok.lab.nd prev.labeled.nd (List.Subset.refl _) prev.sub
  · intro u hu
    exact (List.mem_append.mp hu).elim (ok.lab.mem u) (prev.labeled.mem u)
  · have paid := prev.paid
    rw [if_neg (by simp [fresh] : ¬ r.cut = true)] at paid
    simp only [total_append,total,Bool.false_eq_true,if_false]
    exact cost_fresh paid rfl
  · intro S old start closed
    obtain ⟨hd,tl⟩ := PrizeFlow.flat_append.mp closed
    obtain ⟨eq,all⟩ := ok.agree S hd
    have src := start rfl
    obtain ⟨dst,rest⟩ := prev.reach S old (fun _ => eq.symm.trans src) tl
    exact ⟨dst,fun u hu => (List.mem_append.mp hu).elim (fun h => (all u h).trans src) (rest u)⟩

theorem Journey.recovered (j : Journey q G x y as) (nd : (items as).Nodup) (seen : List Nat) :
    Recovered q G x y as seen (recover seen as) := by
  induction j with
  | @nil v _ =>
    refine ⟨List.Subset.refl _,by simp [recover],by simp [recover],
      ⟨nd,by simp [recover]⟩,?_,fun _ _ h _ => ⟨h rfl,by simp [recover]⟩⟩
    change (0:Rat) ≤ 0 + reward*0+0
    grind
  | @cons a v as hd tl ih =>
    have prev := ih (List.nodup_append.mp (show (a.labels ++ items as).Nodup from nd)).2.1
    rw [recover]
    split
    · exact prev.skip hd (by assumption)
    · rename_i h
      have off := Bool.eq_false_iff.mpr h
      split
      · rename_i yes
        obtain ⟨u,hu,hit⟩ := List.any_eq_true.mp yes
        exact prev.repeatBlock hd off hu (of_decide_eq_true hit)
      · rename_i no
        apply prev.takeBlock hd off _ nd
        exact fun u hu mem => no (List.any_eq_true.mpr ⟨_,hu,decide_eq_true mem⟩)

end KMST.Test
