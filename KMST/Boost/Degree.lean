import KMST.Boost.Limb

namespace KMST.Boost.Predicted
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable {X : List Nat} {a b c : Nat → Nat} {u v w : Nat}
    {S R : State} {i : Input}

variable [f : Funding] {p : Nat} {P : Tree} {ev : Alarm} {t : Tree}

/-- Account for the attachment like an extra active root even during
intervals when its own component has no remaining funds. -/
def corrected (t : Tree) (S : State) (p x : Nat) :=
  imbalanceAt t (part S x) + 2 * bit (x == S.color p)

theorem corrected_sum (ok : Trimmed i a p t) (inv : Invariant i S) :
    total (corrected t S p) i.vertices = 0 := by
  have valid : ∀ v ∈ t.vertices, S.color v ∈ i.vertices :=
    fun v hv => List.mem_range.mpr (inv.inRange _ (ok.tree.valid v hv))
  have yes := valid p (ok.keep List.mem_cons_self)
  have nd : i.vertices.Nodup := List.nodup_range
  have sum : total (fun x => imbalanceAt t (part S x)) i.vertices = -2 :=
    tree_sum ok.tree nd _ valid
  unfold corrected
  rw [total_add,sum,total_mul,total_bit,← List.count_eq_countP,nd.count,if_pos yes]
  decide +kernel

theorem corrected_idle (conn : Connected i.G) (ok : Trimmed i a p t)
    (hp : current i S ev ∈ (run i).phases) (dt : 0 < ev.time)
    (x : Nat) (away : x ∉ activeIds i S) : 0 ≤ corrected t S p x := by
  have eq := degree_identity ok.tree (limb_joined conn ok hp x)
  have nn := Rat.natCast_nonneg (a := degree (part S x) t.edges)
  unfold corrected
  by_cases same : x = S.color p
  · simp only [same,BEq.rfl,bit,if_true] at eq nn ⊢
    split at eq <;> grind
  have ne : (x == S.color p) = false := by simp [same]
  rw [ne,show bit false = 0 by rfl]
  cases hit : t.vertices.any (part S x) with
  | false =>
    rw [hit,show bit false = 0 by rfl] at eq
    grind
  | true =>
    obtain ⟨v,hv,yes⟩ := List.any_eq_true.mp hit
    have col : S.color v = x := eq_of_beq yes
    let ph := current i S ev
    have idle : ph.idle v = true := idle_iff.mpr ⟨dt,fun w hw he =>
      away (List.mem_map.mpr ⟨w,hw,he.trans col⟩)⟩
    have mem : ph.group v ∈ inactive i :=
      List.mem_flatMap.mpr ⟨ph,hp,List.mem_map.mpr ⟨v,List.mem_filter.mpr
        ⟨List.mem_range.mpr (ok.tree.valid v hv),idle⟩,rfl⟩⟩
    have no : (ph.group v).side p = false := by
      change (S.color p == S.color v) = false
      simp [col,Ne.symm same]
    have le : 2 ≤ degree (part S x) t.edges := by
      rw [← col]
      exact limb_twice ok mem no hv (ph.group v).own
    have := Rat.natCast_le_natCast.mpr le
    rw [hit,show bit true = 1 by rfl] at eq
    grind

def ticket (P : Tree) (a : Nat → Nat) (p : Nat) : Growth.Test :=
  fun x => !P.vertices.any x.side && (a x.owner == p)

theorem point_degree (ok : Trimmed i a p t) (compatible : Compatible P.vertices S.color a)
    (v : Nat) (joined : Joined t (part S (S.color v))) :
    (boundary (site S v) t.edges : Rat) ≤
      corrected t S p (S.color v) + 2 * bit (ticket P a p (site S v)) := by
  change (degree (part S (S.color v)) t.edges : Rat) ≤ _
  rw [degree_identity ok.tree joined]
  unfold corrected
  cases hit : t.vertices.any (part S (S.color v)) with
  | false =>
    simp only [bit,Bool.false_eq_true,if_false]
    split <;> split <;> grind
  | true =>
    obtain ⟨w,hw,yes⟩ := List.any_eq_true.mp hit
    have col : S.color w = S.color v := eq_of_beq yes
    have label : a w = p := eq_of_beq (List.mem_filter.mp (ok.vertices.subset hw)).2
    by_cases yes : marked P.vertices S.color w
    · have eq : S.color v = S.color p := col.symm.trans
        ((compatible.inPlace w yes).2.symm.trans (congrArg _ label))
      rw [beq_iff_eq.mpr eq]
      simp only [bit,if_true]
      split <;> grind
    · have fee : ticket P a p (site S v) = true := by
        have no : P.vertices.any (site S v).side = false := by
          apply List.any_eq_false.mpr
          intro u hu hh
          exact yes ⟨u,hu,(eq_of_beq hh).trans col.symm⟩
        exact Bool.and_eq_true_iff.mpr ⟨by simp [no],
          beq_iff_eq.mpr ((compatible.unified w v yes col).symm.trans label)⟩
      rw [fee]
      simp only [bit,if_true]
      split <;> grind

end KMST.Boost.Predicted
