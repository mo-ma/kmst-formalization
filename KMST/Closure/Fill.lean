import KMST.Closure.Advance

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Executable interpolation for a single requirement change. Try the two
orientations of every edge for each possible destination. Only bounded
quantifiers over given lists are used in these tests. -/
namespace KMST.Closure
open Growth

instance (c : Site) (xs : List Nat) : Decidable (Hits c xs) := by
  unfold Hits;infer_instance

instance (c : Site) (xs : List Nat) : Decidable (Avoids c xs) := by
  unfold Avoids;infer_instance

instance (e : Edge) (a v : Nat) : Decidable (Ends e a v) := by
  unfold Ends;infer_instance

instance (F : Tree) (xs : List Nat) (y : Nat) (e : Edge) (a v : Nat) :
    Decidable (Gate F xs y e a v) :=
  decidable_of_iff (e ∈ F.edges ∧ Ends e a v ∧ a ∈ xs ∧ v ∉ xs ∧ shore F e y = shore F e v)
    ⟨fun ⟨he,ends,old,fresh,eq⟩ => ⟨he,ends,old,fresh,eq⟩,
     fun ⟨he,ends,old,fresh,eq⟩ => ⟨he,ends,old,fresh,eq⟩⟩

namespace Gap

instance (p : Gap) (xs : List Nat) (v : Nat) : Decidable (p.Exposed xs v) :=
  decidable_of_iff _ exposed_iff.symm

instance (p : Gap) (xs : List Nat) (q : Site) : Decidable (p.Leaf xs q) := by
  unfold Leaf;infer_instance

theorem bounded {p : Gap} {xs : List Nat} {P : Nat → Prop} :
    (∃ v ∈ p.F.vertices, p.Exposed xs v ∧ P v) ↔ ∃ v, p.Exposed xs v ∧ P v :=
  ⟨fun ⟨_,_,hv,h⟩ => ⟨_,hv,h⟩,fun ⟨_,hv,h⟩ => ⟨_,hv.valid,hv,h⟩⟩

instance (p : Gap) (xs : List Nat) (c : Site) : Decidable (p.Conflict xs c) := by
  unfold Conflict
  have dec : Decidable (∃ v, p.Exposed xs v ∧ c.side v = true) := decidable_of_iff _ bounded
  infer_instance

instance (p : Gap) (xs : List Nat) : Decidable (∃ v, p.Exposed xs v) :=
  decidable_of_iff (∃ v ∈ p.F.vertices, p.Exposed xs v)
    ⟨fun ⟨_,_,h⟩ => ⟨_,h⟩,fun ⟨_,h⟩ => ⟨_,h.valid,h⟩⟩

instance (p : Gap) (xs : List Nat) (y : Nat) : Decidable (p.Goal xs y) :=
  decidable_of_iff ((p.Exposed xs y ∨ ((¬ ∃ v, p.Exposed xs v) ∧ y = p.z)) ∧
    ∀ c ∈ p.H, p.Conflict xs c → c.side y = true)
    ⟨fun ⟨a,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,b⟩⟩

instance (p : Gap) (xs : List Nat) (y : Nat) (e : Edge) (a v : Nat) :
    Decidable (p.Step xs y e a v) :=
  decidable_of_iff (p.Goal xs y ∧ Gate p.F xs y e a v ∧
    ∀ q ∈ p.D, p.Leaf xs q → q.side a = true)
    ⟨fun ⟨x,g,l⟩ => ⟨x,g,l⟩,fun ⟨x,g,l⟩ => ⟨x,g,l⟩⟩

structure Trial where
  y : Nat
  e : Edge
  a : Nat
  v : Nat

def trials (p : Gap) : List Trial := p.F.vertices.flatMap fun y =>
  p.F.edges.flatMap fun e => [⟨y,e,e.u,e.v⟩,⟨y,e,e.v,e.u⟩]

def validTrial (p : Gap) (xs : List Nat) (t : Trial) := decide (p.Step xs t.y t.e t.a t.v)

def advance (p : Gap) (xs : List Nat) : Nat :=
  ((p.trials.find? (p.validTrial xs)).map Trial.v).getD p.z

def insertN (p : Gap) : Nat → List Nat → Nat → List Nat × Nat
  | 0, xs, u => (xs,u)
  | n+1, xs, _ => let v := p.advance xs; insertN p n (v::xs) v

def fill (p : Gap) (k : Nat) : List Nat × Nat :=
  let start := p.small.vertices
  p.insertN (k - start.length) start (p.Z.headD p.z)

def output (p : Gap) (k : Nat) := p.part (p.fill k).1

variable {G : Graph} {p : Gap} {xs : List Nat} {u k : Nat}

theorem trial_count (p : Gap) : p.trials.length = p.F.vertices.length * (p.F.edges.length * 2) := by
  have fixed (y : Nat) : (p.F.edges.flatMap fun e =>
      [Trial.mk y e e.u e.v,Trial.mk y e e.v e.u]).length = p.F.edges.length * 2 := by
    induction p.F.edges with
    | nil => rfl
    | cons e es ih => simp [ih,Nat.add_mul]
  unfold trials
  induction p.F.vertices with
  | nil => simp
  | cons y xs ih =>
    rw [List.flatMap_cons,List.length_append,fixed,ih,List.length_cons,Nat.add_mul]
    omega

theorem advance_spec (h : p.Valid G) (cur : p.Current xs u)
    (more : xs.length < p.large.vertices.length) :
    p.Current (p.advance xs :: xs) (p.advance xs) := by
  unfold advance
  cases eq : p.trials.find? (p.validTrial xs) with
  | none =>
    obtain ⟨y,e,a,v,s⟩ := step_exists h cur more
    have mem : Trial.mk y e a v ∈ p.trials := by
      have hy := h.right.vertices.subset (s.goal.destination h cur more).1
      refine List.mem_flatMap.mpr ⟨_,hy,List.mem_flatMap.mpr ⟨_,s.gate.edge,?_⟩⟩
      rcases s.gate.ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp
    exact False.elim (List.find?_eq_none.mp eq _ mem (decide_eq_true s))
  | some t =>
    have ht := List.find?_some eq
    unfold validTrial at ht
    have st : p.Step xs t.y t.e t.a t.v := of_decide_eq_true ht
    exact st.next h cur more

theorem insert_spec (h : p.Valid G) (n : Nat) (cur : p.Current xs u)
    (room : xs.length + n ≤ p.large.vertices.length) :
    p.Current (p.insertN n xs u).1 (p.insertN n xs u).2 ∧
    (p.insertN n xs u).1.length = xs.length + n := by
  induction n generalizing xs u with
  | zero => exact ⟨cur,rfl⟩
  | succ n ih =>
    have next := advance_spec h cur (by omega)
    obtain ⟨ok,len⟩ := ih next (by simp;omega)
    refine ⟨ok,?_⟩
    rw [insertN,len,List.length_cons];omega

theorem fill_spec (h : p.Valid G) (lo : p.small.vertices.length ≤ k)
    (hi : k ≤ p.large.vertices.length) :
    p.Current (p.fill k).1 (p.fill k).2 ∧ (p.fill k).1.length = k ∧
    Unordered G (p.output k) ∧ (p.output k).vertices.length = k := by
  have hr : p.Z.headD p.z ∈ p.Z := by
    have := h.ne
    cases eq : p.Z with
    | nil => contradiction
    | cons => simp
  obtain ⟨ok,len⟩ := insert_spec h (k-p.small.vertices.length) (start h hr) (by omega)
  have size : (p.fill k).1.length = k := len.trans (by omega)
  refine ⟨ok,size,ok.tree h,?_⟩
  have inPart : (p.fill k).1 ⊆ (p.output k).vertices := fun _ hw => ok.inPart h hw
  have back : (p.output k).vertices ⊆ (p.fill k).1 :=
    fun _ hw => mark_mem.mp (List.mem_filter.mp hw).2
  exact (Nat.le_antisymm (length_subset (ok.tree h).distinct back)
    (length_subset ok.distinct inPart)).trans size

end Gap
end KMST.Closure
