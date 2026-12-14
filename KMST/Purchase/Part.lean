import KMST.Augment.Bound
import KMST.Bridge.First

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A residual connected part at each vertex, processed in reverse
attachment order. A heavy edge releases its child part. A light edge
combines two residual parts, flushing once the threshold is reached. -/
namespace KMST.Purchase
open Growth

structure Part where
  center : Nat
  nodes : List Nat
  edges : List Edge

def Part.cost (p : Part) := total Edge.weight p.edges
def unitPart (v : Nat) : Part := ⟨v,[v],[]⟩
def join (e : Edge) (b d : Part) : Part := ⟨e.u,b.nodes ++ d.nodes,e :: (b.edges ++ d.edges)⟩

structure Sound (G : Graph) (X : List Nat) (b : Part) : Prop where
  center : b.center ∈ b.nodes
  inside : b.nodes ⊆ X
  input : b.edges ⊆ G.oriented
  reach : ∀ S : Nat → Bool, (∀ e ∈ b.edges, S e.u = S e.v) →
    ∀ w ∈ b.nodes, S w = S b.center

abbrev Table := Nat → Part

def store (T : Table) (v : Nat) (p : Part) : Table := fun u => if u = v then p else T u

def group (h : Rat) (r : Nat) : List Edge → Table → List Part
  | [], T => [T r]
  | e::es, T =>
    if h ≤ e.weight then T e.v :: group h r es T
    else
      let p := join e (T e.u) (T e.v)
      if h ≤ p.cost then p :: group h r es (store T e.u (unitPart e.u))
      else group h r es (store T e.u p)

def root (xs : List Nat) := xs.getLast?.getD 0
def splitTree (h : Rat) (t : Tree) := group h (root t.vertices) t.edges unitPart

def budgetLeft (T : Table) (xs : List Nat) (es : List Edge) :=
  total Edge.weight es + total (fun v => (T v).cost) xs

structure Residual (G : Graph) (X xs : List Nat) (h : Rat) (T : Table) : Prop where
  sound : ∀ v ∈ xs, Sound G X (T v)
  center : ∀ v ∈ xs, (T v).center = v
  small : ∀ v ∈ xs, (T v).cost < h

structure Grouped (G : Graph) (X : List Nat) (h pay : Rat) (m : Nat)
    (ps : List Part) : Prop where
  sound : ∀ p ∈ ps, Sound G X p
  small : ∀ p ∈ ps, p.cost ≤ 3 * h
  sum : total Part.cost ps ≤ pay
  count : ((ps.length : Rat) - 1) * h ≤ pay
  length : ps.length ≤ m

variable {G : Graph} {X xs : List Nat} {T : Table} {h pay : Rat} {m : Nat}
  {b d : Part} {e : Edge} {es : List Edge} {ps : List Part} {v : Nat}

theorem nonneg (p : Part) : 0 ≤ p.cost := Tree.nonneg ⟨p.nodes,p.edges⟩

theorem unit_sound (hw : v ∈ X) : Sound G X (unitPart v) :=
  ⟨List.mem_cons_self,by simpa [unitPart] using hw,by simp [unitPart],by simp [unitPart]⟩

theorem join_sound (hb : Sound G X b) (hd : Sound G X d) (he : e ∈ G.oriented)
    (hu : b.center = e.u) (hv : d.center = e.v) : Sound G X (join e b d) := by
  refine ⟨List.mem_append_left _ (hu ▸ hb.center : e.u ∈ b.nodes),List.append_subset.mpr ⟨hb.inside,hd.inside⟩,
    List.cons_subset.mpr ⟨he,List.append_subset.mpr ⟨hb.input,hd.input⟩⟩,?_⟩
  intro S closed w hw
  have same := closed e List.mem_cons_self
  rcases List.mem_append.mp hw with left|right
  · exact (hb.reach S (fun a ha => closed a (List.mem_cons_of_mem _ (List.mem_append_left _ ha)))
      _ left).trans (congrArg S hu)
  · exact (hd.reach S (fun a ha => closed a (List.mem_cons_of_mem _ (List.mem_append_right _ ha)))
      _ right).trans ((congrArg S hv).trans same.symm)

theorem join_cost (e : Edge) (b d : Part) : (join e b d).cost = e.weight + (b.cost + d.cost) := by
  simp only [join,Part.cost,total,total_append]

theorem Residual.tail (ok : Residual G X (v::xs) h T) : Residual G X xs h T :=
  ⟨(List.forall_mem_cons.mp ok.sound).2,(List.forall_mem_cons.mp ok.center).2,
    (List.forall_mem_cons.mp ok.small).2⟩

theorem Residual.update (ok : Residual G X xs h T) (sound : Sound G X b)
    (center : b.center = v) (small : b.cost < h) : Residual G X xs h (store T v b) := by
  constructor
  · intro u hu;unfold store;split
    · exact sound
    · exact ok.sound _ hu
  · intro u hu;unfold store;split
    · exact center.trans (by symm;assumption)
    · exact ok.center _ hu
  · intro u hu;unfold store;split
    · exact small
    · exact ok.small _ hu

theorem update_price (nd : xs.Nodup) (mem : v ∈ xs) (es : List Edge) (T : Table) (b : Part) :
    budgetLeft (store T v b) xs es + (T v).cost = budgetLeft T xs es + b.cost := by
  obtain ⟨l,r,rfl⟩ := List.append_of_mem mem
  have fresh : v ∉ l ++ r := by
    have ok := List.nodup_append.mp nd
    intro h
    rcases List.mem_append.mp h with hl|hr
    · exact ok.2.2 _ hl _ List.mem_cons_self rfl
    · exact (List.nodup_cons.mp ok.2.1).1 hr
  have eq : total (fun x => (store T v b x).cost) (l ++ r) =
      total (fun x => (T x).cost) (l ++ r) :=
    total_congr (by intro x hx;have ne : x ≠ v := fun same => fresh (same ▸ hx)
                    simp [store,ne])
  rw [total_append,total_append] at eq
  unfold budgetLeft
  rw [total_append,total,total_append (fun x => (T x).cost),total]
  have set : store T v b v = b := if_pos rfl
  rw [set];grind

theorem Grouped.release (prev : Grouped G X h pay m ps) (sound : Sound G X b)
    (small : b.cost ≤ 3*h) {new : Rat} (bound : pay + b.cost ≤ new)
    (fee : pay + h ≤ new) : Grouped G X h new (m+1) (b::ps) := by
  refine ⟨List.forall_mem_cons.mpr ⟨sound,prev.sound⟩,
    List.forall_mem_cons.mpr ⟨small,prev.small⟩,?_,?_,Nat.succ_le_succ prev.length⟩
  · rw [total];have := prev.sum;grind
  · rw [List.length_cons,Rat.natCast_add];have := prev.count;grind

end KMST.Purchase
