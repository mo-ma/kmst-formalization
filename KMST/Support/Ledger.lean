import KMST.Support.Branch

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The comparison ledger for the actual compressed sequence. Each
entry records the losses of the pre-split rows. The conservation proof
therefore survives the removal of arbitrary zero-weight histories. -/
namespace KMST.Support
open Growth Accounts

variable {α β : Type} {xs : List (Weight α)} {next : α → List (Weight β)}
  {p : Parameters} {P U D C : Rat} {f : α → Rat} {g : β → Rat}

def values (xs : List (Weight α)) (f : α → Rat) : List Value :=
  xs.map fun d =>
    ⟨if 0 ≤ d.mass then d.mass else 0,f d.item,by split <;> grind⟩

theorem values_spec (law : Law xs) (f : α → Rat) :
    total Value.mass (values xs f) = 1 ∧ expected (values xs f) = avg xs f ∧
    ∀ a ∈ values xs f, ∃ d ∈ xs, a.amount = f d.item := by
  refine ⟨?_,?_,?_⟩
  · rw [values,total_map]
    refine Eq.trans ?_ law.2
    apply total_congr
    intro d hd;exact if_pos (law.1 d hd)
  · rw [expected,values,total_map]
    apply total_congr
    intro d hd
    dsimp only;rw [if_pos (law.1 d hd)]
  · intro a ha
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
    exact ⟨d,hd,rfl⟩

/-- The cumulative amounts refer to one fixed rooted comparator. -/
structure Book (p : Parameters) (P U D : Rat) (xs : List (Weight α)) (f : α → Rat) : Prop where
  law : Law xs
  history : ∃ es : List (Update p), total Update.frozen es = U ∧ total Update.D es = D ∧
    P - avg xs f = total (fun u => expected u.losses) es

def pureRow (a : α) : List (Weight α) := [⟨a,1⟩]

theorem pure_law (a : α) : Law (pureRow a) := by
  rw [Law,Safe,pureRow,List.forall_mem_cons]
  exact ⟨⟨show (0 : Rat) ≤ 1 by decide,by simp⟩,Rat.add_zero _⟩

theorem pure_avg (a : α) (f : α → Rat) : avg (pureRow a) f = f a := by
  simp [pureRow,avg,total,Rat.one_mul,Rat.add_zero]

theorem Book.start (p : Parameters) (a : α) (f : α → Rat) :
    Book p (f a) 0 0 (pureRow a) f := by
  refine ⟨pure_law _,[],rfl,rfl,?_⟩
  rw [pure_avg,total];grind

theorem Book.same (h : Book p P U D xs f) {ys : List (Weight β)} (law : Law ys)
    (eq : avg ys g = avg xs f) : Book p P U D ys g := by
  obtain ⟨es,a,b,c⟩ := h.history
  exact ⟨law,es,a,b,by rw [eq];exact c⟩

theorem Book.record (h : Book p P U D xs f) {ys : List (Weight β)}
    (law : Law ys) (v : α → Rat) (eq : avg ys g = avg xs v)
    (frozen delta : Rat)
    (loss : ∀ d ∈ xs, f d.item - v d.item ≤ (1-p.beta)*delta + frozen) :
    Book p P (U+frozen) (D+delta) ys g := by
  obtain ⟨es,hu,hd,hb⟩ := h.history
  let diff := fun a => f a - v a
  obtain ⟨norm,expect,each⟩ := values_spec h.law diff
  have row : ∀ a ∈ values xs diff, a.amount ≤ (1-p.beta)*delta + frozen := by
    intro a ha
    obtain ⟨d,hd,hit⟩ := each a ha
    rw [hit];exact loss d hd
  let u : Update p := ⟨delta,frozen,values xs diff,norm,row⟩
  refine ⟨law,u::es,?_,?_,?_⟩
  · rw [total,hu];exact Rat.add_comm _ _
  · rw [total,hd];exact Rat.add_comm _ _
  · have sub : avg xs diff = avg xs f - avg xs v := by
      simpa only [Rat.one_mul,diff] using avg_sub xs f v 1
    rw [total,eq,← hb]
    change _ = expected (values xs diff) + _
    rw [expect,sub];grind

theorem Book.branch (h : Book p P U D xs f) (vs : List Nat) (acct : β → Nat → Rat)
    (laws : ∀ d ∈ xs, Law (next d.item)) {us : List Nat} (sub : us ⊆ vs)
    (frozen delta : Rat)
    (loss : ∀ d ∈ xs, f d.item - avg (next d.item) (onSet acct us) ≤
        (1-p.beta)*delta + frozen) :
    Book p P (U+frozen) (D+delta) (update vs acct next xs) (onSet acct us) := by
  obtain ⟨law,_,_,mean⟩ := update_spec vs acct h.law laws
  exact h.record law _ (mean us sub) frozen delta loss

theorem Book.finish (h : Book p P U D xs f) (spending : P - U + p.beta * D ≤ C)
    (negative : ∀ d ∈ xs, p.gamma * f d.item ≤ C) :
    Nonempty (Ledger p U C P) := by
  obtain ⟨es,hu,hd,hb⟩ := h.history
  obtain ⟨norm,expect,each⟩ := values_spec h.law f
  refine ⟨⟨es,values xs f,hu,norm,by rw [hd];exact spending,by rw [expect];exact hb,?_⟩⟩
  intro a ha
  obtain ⟨d,hd,eq⟩ := each _ ha
  rw [eq];exact negative d hd

end KMST.Support
