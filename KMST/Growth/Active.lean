import KMST.Growth.Degree
import KMST.Metric.Closure

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Active degrees of the executable pruned tree, phase by phase. -/
namespace KMST.Growth
variable [funding : Funding]

variable {i : Input} {s : State} {b : Alarm} {t : Tree}

def activeIds (i : Input) (s : State) := (leaders i s).map s.color
def part (s : State) (a : Nat) := fun v => s.color v == a

theorem ids_distinct (i : Input) (s : State) : (activeIds i s).Nodup := by
  apply Metric.nodup_map_inverse (g := fun c => (leader i s c).getD 0)
    (List.Nodup.sublist List.filter_sublist List.nodup_range)
  intro w hw
  have eq : leader i s (s.color w) = some w := eq_of_beq (List.mem_filter.mp hw).2
  rw [eq]; rfl

theorem ids_valid (h : Invariant i s) : activeIds i s ⊆ i.vertices := by
  intro x hx
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hx
  exact List.mem_range.mpr (h.inRange _ (List.mem_range.mp (List.mem_filter.mp hv).1))

theorem idle_term (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices)
    (hp : current i s b ∈ (run i).phases) (dt : 0 < b.time)
    (a : Nat) (away : a ∉ activeIds i s) :
    0 ≤ imbalanceAt (pruned i) (part s a) := by
  have tree := (prune_spec conn valid).1.tree
  have j : Joined (pruned i) (part s a) := pruned_joined conn valid hp a
  have eq := degree_identity tree j
  cases hit : (pruned i).vertices.any (part s a) with
  | false =>
    rw [hit] at eq
    have := Rat.natCast_nonneg (a := degree (part s a) (pruned i).edges)
    simp only [bit,Bool.false_eq_true,if_false] at eq
    grind
  | true =>
    obtain ⟨v,hv,yes⟩ := List.any_eq_true.mp hit
    have col : s.color v = a := eq_of_beq yes
    let p := current i s b
    have idle : p.idle v = true := by
      apply idle_iff.mpr
      refine ⟨dt,?_⟩
      intro w hw he
      exact away (List.mem_map.mpr ⟨w,hw,he.trans col⟩)
    have mem : p.group v ∈ inactive i :=
      List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨v,List.mem_filter.mpr
        ⟨List.mem_range.mpr (tree.valid v hv),idle⟩,rfl⟩⟩
    have le : 2 ≤ degree (part s a) (pruned i).edges := by
      rw [← col]
      exact pruned_twice conn valid mem hv (p.group v).own
    rw [hit] at eq
    simp only [bit,if_true] at eq
    have := Rat.natCast_le_natCast.mpr le
    grind

def degreeRate (ss : List Site) (es : List Edge) :=
  total (fun c => (boundary c es : Rat)) ss

theorem rate_identity (h : Unordered i.G t) (root : i.root ∈ t.vertices)
    (j : ∀ a, Joined t (part s a)) :
    degreeRate (batch i s) t.edges =
    total (fun a => imbalanceAt t (part s a)) (activeIds i s) +
      2 * (rate (batch i s) (meets i t.vertices) + 1) := by
  have eq (w : Nat) : ((boundary (site s w) t.edges : Nat) : Rat) =
      imbalanceAt t (part s (s.color w)) +
      2 * (bit (meets i t.vertices (site s w)) + bit (contains i.root (site s w))) := by
    have e := degree_identity h (j (s.color w))
    change (degree (part s (s.color w)) t.edges : Rat) = _
    rw [e]
    have val : bit (t.vertices.any (part s (s.color w))) =
        bit (meets i t.vertices (site s w)) + bit (contains i.root (site s w)) := by
      change bit (t.vertices.any (site s w).side) = _
      cases hr : (site s w).side i.root with
      | true =>
        have hit : t.vertices.any (site s w).side = true :=
          List.any_eq_true.mpr ⟨_,root,hr⟩
        simp [meets,nonroot,contains,bit,hr,hit,Rat.zero_add]
      | false => simp [meets,nonroot,contains,bit,hr,Rat.add_zero]
    rw [val]
  have one := one_rate (i := i) s (List.mem_range.mpr i.validRoot) List.mem_cons_self
  rw [← one]
  unfold degreeRate batch activeIds rate
  simp only [total_map,eq,total_add,total_mul]
  rfl

theorem active_degree (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices)
    (ok : Invariant i s) (hp : current i s b ∈ (run i).phases) (dt : 0 < b.time) :
    degreeRate (batch i s) (pruned i).edges ≤
      2 * rate (batch i s) (meets i (pruned i).vertices) := by
  have tree := (prune_spec conn valid).1
  have j (a : Nat) : Joined (pruned i) (part s a) := pruned_joined conn valid hp a
  have sub := subset_total (f := fun a => imbalanceAt (pruned i) (part s a))
    (ids_distinct i s) List.nodup_range (ids_valid ok)
    (fun a _ away => idle_term conn valid hp dt a away)
  have sum : total (fun a => imbalanceAt (pruned i) (part s a)) i.vertices = -2 :=
    tree_sum tree.tree List.nodup_range s.color
      (fun v hv => List.mem_range.mpr (ok.inRange _ (tree.tree.valid v hv)))
  unfold Input.vertices at sum
  rw [sum] at sub
  rw [rate_identity tree.tree (tree.keep List.mem_cons_self) j]
  grind

end KMST.Growth
