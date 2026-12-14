import KMST.Closure.Fill
import KMST.Flow.Transfer

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Common hierarchy at a price boundary. Positive sites are recognized
by their actual durations, including charges of the root component. -/
namespace KMST.Bridge
open Growth Closure Param Search

def positive (t : Trace) := (t.filter (fun a => decide (0 < a.2))).map Prod.fst
def active (i : Input) := positive (run i).trace
def atom (v : Nat) : Site := ⟨fun u => u == v,v,by simp⟩
def core (i : Input) := whole :: (i.vertices.map atom ++ active i)
def family (i j : Input) := core i ++ inactive j

variable {i j : Input} {t : Trace} {c : Site} {p : Form} {x z : Rat}

theorem positive_iff : c ∈ positive t ↔ ∃ d, (c,d) ∈ t ∧ 0 < d := by
  constructor
  · intro h
    obtain ⟨⟨a,d⟩,mem,eq⟩ := List.mem_map.mp h
    change a = c at eq
    subst a
    exact ⟨d,(List.mem_filter.mp mem).1,of_decide_eq_true (List.mem_filter.mp mem).2⟩
  · rintro ⟨d,mem,pos⟩
    exact List.mem_map.mpr ⟨(c,d),List.mem_filter.mpr ⟨mem,decide_eq_true pos⟩,rfl⟩

theorem mass_positive (ok : Nonneg t) (hc : c ∈ positive t) {q : Test} (yes : q c = true) :
    0 < mass t q := by
  obtain ⟨d,mem,pos⟩ := positive_iff.mp hc
  clear hc
  induction t with
  | nil => contradiction
  | cons pair t ih =>
    obtain ⟨a,b⟩ := pair
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    change 0 ≤ b at head
    rw [mass_cons]
    rcases List.mem_cons.mp mem with eq|mem
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      rw [if_pos yes];have := mass_nonneg tail q;grind
    · have := ih tail mem;split <;> grind

theorem mass_witness {q : Test} (pos : 0 < mass t q) :
    ∃ c ∈ positive t, q c = true := by
  induction t with
  | nil => exact False.elim (Rat.lt_irrefl (show (0 : Rat) < 0 from pos))
  | cons pair t ih =>
    obtain ⟨c,d⟩ := pair
    rw [mass_cons] at pos
    by_cases hit : 0 < d ∧ q c = true
    · exact ⟨_,positive_iff.mpr ⟨d,List.mem_cons_self,hit.1⟩,hit.2⟩
    have tail : 0 < mass t q := by split at pos <;> grind
    obtain ⟨s,h,yes⟩ := ih tail
    obtain ⟨e,he,ne⟩ := positive_iff.mp h
    exact ⟨_,positive_iff.mpr ⟨e,List.mem_cons_of_mem _ he,ne⟩,yes⟩

theorem transfer {u : Trace} (ok : Nonneg t) (equal : Flow.Equal t u)
    (hc : c ∈ positive t) : c ∈ positive u := by
  classical
  let q : Test := fun a => decide (a = c)
  have pos := mass_positive ok hc (q := q) (by simp [q])
  rw [equal q] at pos
  obtain ⟨a,ha,hit⟩ := mass_witness pos
  have eq : a = c := of_decide_eq_true hit
  exact eq ▸ ha

theorem historical {d : Rat} (hc : (c,d) ∈ (run i).trace) : Historical i c := by
  have loop (s : State) (n : Nat)
      (old : ∀ a ∈ s.trace, ∃ b ∈ s.phases, ∃ v, a.1 = b.group v) :
      ∀ a ∈ (iterate i n s).trace, ∃ b ∈ (iterate i n s).phases, ∃ v, a.1 = b.group v := by
    induction n generalizing s with
    | zero => exact old
    | succ n ih =>
      rw [iterate]
      cases next i s with
      | none => exact old
      | some b =>
        apply ih
        intro a ha
        rcases List.mem_append.mp ha with now|prev
        · obtain ⟨site,hs,rfl⟩ := List.mem_map.mp now
          obtain ⟨w,_,rfl⟩ := List.mem_map.mp hs
          exact ⟨_,List.mem_cons_self,w,rfl⟩
        · obtain ⟨r,hr,h⟩ := old a prev
          exact ⟨r,List.mem_cons_of_mem _ hr,h⟩
  exact loop initial _ (by intro _ h;contradiction) _ hc

theorem sampled_history (lim : Limiting i p x z) (conn : Connected i.G)
    (hc : c ∈ active (point i p z)) : Historical (point i p x) c := by
  classical
  let q : Test := fun a => decide (a = c)
  have pos := mass_positive (run_spec _).1.dual.positive hc (q := q) (by simp [q])
  obtain ⟨⟨a,d⟩,mem,hit⟩ := lim.support conn q pos
  have eq : a = c := of_decide_eq_true hit
  subst a;exact historical mem

theorem atom_compatible (v : Nat) (s : Mask) : Compatible (atom v).side s := by
  cases eq : s v with
  | false =>
    refine Or.inr (Or.inr ?_)
    intro u h yes
    have same : u = v := eq_of_beq h
    subst u;rw [eq] at yes;contradiction
  | true =>
    apply Or.inl
    intro u h
    have same : u = v := eq_of_beq h
    exact same ▸ eq

theorem atom_joined (i : Input) (v : Nat) : Joined (raw i) (atom v).side := by
  have size : (raw i).vertices.countP (atom v).side ≤ 1 := by
    change i.vertices.countP (fun u => u == v) ≤ 1
    rw [← List.count_eq_countP,(show i.vertices.Nodup from List.nodup_range).count]
    split <;> decide
  unfold Joined;omega

theorem family_of_history (conn : Connected j.G)
    (histories : ∀ c ∈ active i, Historical j c) : Family (raw j) (family i j) := by
  let H := family i j
  have casesH (s : Site) (hs : s ∈ H) :
      s = whole ∨ (∃ v, s = atom v) ∨ Historical j s := by
    simp only [H,family,core,List.mem_append,List.mem_cons,List.mem_map] at hs
    rcases hs with (eq|⟨v,_,eq⟩|mem)|mem
    · exact Or.inl eq
    · exact Or.inr (Or.inl ⟨_,eq.symm⟩)
    · exact Or.inr (Or.inr (histories _ mem))
    · exact Or.inr (Or.inr (of_inactive mem))
  constructor
  · intro a ha b hb
    rcases casesH a ha with rfl|⟨v,rfl⟩|hist
    · exact Or.inr (Or.inl (fun _ _ => rfl))
    · exact atom_compatible _ _
    rcases casesH b hb with rfl|⟨v,rfl⟩|prev
    · exact Or.inl (fun _ _ => rfl)
    · exact (atom_compatible _ _).symm
    · exact hist.compatible prev
  · intro a ha
    rcases casesH a ha with rfl|⟨v,rfl⟩|hist
    · change (raw j).vertices.countP (fun _ => true) ≤ (raw j).edges.countP (fun _ => true) + 1
      have tree : Unordered j.G (raw j) := raw_tree conn
      simp [tree.count]
    · exact atom_joined _ _
    · exact hist.joined

theorem common_family (lim : Limiting i p x z) (conn : Connected i.G) :
    Family (raw (point i p x)) (family (point i p z) (point i p x)) :=
  family_of_history conn (fun _ hc => sampled_history lim conn hc)

end KMST.Bridge
