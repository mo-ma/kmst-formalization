import KMST.PrizeFlow.Clock

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A joint bound on intervals, tied expirations and connections. The
second partition starts at singletons and remembers only the endpoint
identifications. It must shrink even for an operation internal to a
single present component. -/
namespace KMST.PrizeFlow
open Growth

def labels (i : Input) (s : Cash) := i.vertices.filter (fun v => decide (s.color v = v))
def crossesSet (s : Cash) (E : Set) := ∃ u ∈ E.nodes, ∃ v ∈ E.nodes, s.color u ≠ s.color v
def potential (i : Input) (s shadow : Cash) :=
  ((labels i s).length + (labels i shadow).length)*(i.G.n+1) + (paying i s).length

def limit (n : Nat) := (n+n)*(n+1)+n

variable {i : Input} {a : Budget} {s shadow : Cash} {z : Alarm} {b : Rat}
  {E : Set} {u : Nat}

private theorem filter_sub {p q : Nat → Bool} (l : List Nat)
    (imp : ∀ x, p x = true → q x = true) : (l.filter p).Sublist (l.filter q) := by
  have eq : (l.filter q).filter p = l.filter p := by
    rw [List.filter_filter]
    have h : (fun x => p x && q x) = p := by
      funext x
      cases hp : p x with
      | false => simp
      | true => simp [imp x hp]
    rw [h]
  rw [← eq]
  exact List.filter_sublist

private theorem strict_length {xs ys : List Nat} (sub : xs.Sublist ys)
    {v : Nat} (hv : v ∈ ys) (no : v ∉ xs) : xs.length < ys.length := by
  have := sub.length_le
  have hn : xs.length ≠ ys.length := fun he => no ((sub.eq_of_length he).symm ▸ hv)
  omega

theorem Regular.target_stable (ok : Regular i s) (E : Set) :
    s.color (target i s E) = target i s E := by
  unfold target;split
  · exact ok.rooted
  · exact ok.stable _

theorem Regular.coarser (ok : Regular i s) (E : Set) (b : Rat) :
    (labels i (PrizeFlow.merge i s E b)).Sublist (labels i s) := by
  apply filter_sub
  intro u h
  have eq : (PrizeFlow.merge i s E b).color u = u := of_decide_eq_true h
  apply decide_eq_true
  simp only [PrizeFlow.merge] at eq
  split at eq
  · rw [← eq];exact ok.target_stable _
  · exact eq

theorem Regular.fewer (ok : Regular i s) (valid : E.valid i) (diff : crossesSet s E)
    (b : Rat) : (labels i (PrizeFlow.merge i s E b)).length < (labels i s).length := by
  obtain ⟨u,hu,v,hv,ne⟩ := diff
  have lost : ∃ w ∈ E.nodes, s.color w ≠ target i s E := by
    by_cases h : s.color u = target i s E
    · exact ⟨v,hv,by grind⟩
    · exact ⟨u,hu,h⟩
  obtain ⟨w,hw,no⟩ := lost
  have mem : s.color w ∈ labels i s :=
    List.mem_filter.mpr ⟨ok.index _ (valid hw),decide_eq_true (ok.stable _)⟩
  apply strict_length (ok.coarser _ _) mem
  intro h
  have eq : (PrizeFlow.merge i s E b).color (s.color w) = s.color w :=
    of_decide_eq_true (List.mem_filter.mp h).2
  simp only [PrizeFlow.merge,ok.hit_color,endpoint s hw,↓reduceIte] at eq
  exact no eq.symm

theorem paying_bound (i : Input) (s : Cash) : (paying i s).length ≤ i.G.n :=
  Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)

theorem potential_bound (i : Input) (s shadow : Cash) :
    potential i s shadow ≤ limit i.G.n := by
  have bound (a : Cash) : (labels i a).length ≤ i.G.n :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add (bound s) (bound shadow)))
    (paying_bound _ _)

theorem fewer_steps {t other : Cash}
    (lt : (labels i t).length + (labels i other).length <
      (labels i s).length + (labels i shadow).length) :
    potential i t other < potential i s shadow := by
  have count := Nat.mul_le_mul_right (i.G.n+1) lt
  rw [Nat.succ_mul] at count
  have := paying_bound i t
  unfold potential;omega

theorem purchase_progress (ok : Regular i s) (old : Regular i shadow)
    (valid : E.valid i) (diff : crossesSet shadow E) (b : Rat) :
    potential i (merge i s E b) (merge i shadow E 0) < potential i s shadow :=
  fewer_steps (Nat.add_lt_add_of_le_of_lt (ok.coarser E b).length_le (old.fewer valid diff _))

def pair (e : Edge) : Set := ⟨e.u,[e.v]⟩

theorem valid_pair {e : Edge} (he : e ∈ i.G.edges) : (pair e).valid i := by
  obtain ⟨u,v⟩ := i.G.endpoints _ he
  exact List.cons_subset.mpr ⟨List.mem_range.mpr u,List.cons_subset.mpr ⟨List.mem_range.mpr v,by simp⟩⟩

def act (i : Input) (a : Budget) (z : Alarm) (beta : Rat) :=
  let advanced := a.advance i z.time
  match z.item with
  | .edge e => advanced.add i (pair e) beta 0
  | .payer _ => advanced

theorem ordinary_progress (ok : Regular i a.cash) (cap : Bounded i a.trace)
    (ev : next i a = some z) (shadow : Cash) (beta : Rat) :
    potential i (act i a z beta).cash shadow < potential i a.cash shadow := by
  rw [act]
  cases item : z.item with
  | edge e =>
    obtain ⟨mem,ne,_⟩ := edge_hit ev cap item
    have paid := ok.spend (affordable ev cap)
    have diff : crossesSet (spend a.cash z.time) (pair e) :=
      ⟨_,List.mem_cons_self,_,List.mem_cons_of_mem _ List.mem_cons_self,ne⟩
    exact fewer_steps (Nat.add_lt_add_right (paid.fewer (valid_pair mem) diff (beta*0)) _)
  | payer u =>
    obtain ⟨hu,full⟩ := expires ev item
    have sub : (paying i (spend a.cash z.time)).Sublist (paying i a.cash) := by
      apply filter_sub
      intro v h
      simp only [spend,decide_eq_true_eq] at h ⊢
      split at h <;> grind
    have no : u ∉ paying i (spend a.cash z.time) := by
      intro mem
      have pos : 0 < (spend a.cash z.time).funds u := of_decide_eq_true (List.mem_filter.mp mem).2
      simp only [spend] at pos
      split at pos <;> grind
    exact Nat.add_lt_add_left (strict_length sub hu no) _

end KMST.PrizeFlow
