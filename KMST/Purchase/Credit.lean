import KMST.Purchase.Assign

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Translate first-hit ownership into the quantitative credit fields
of the one-purchase reduction, including reordered prefixes. -/
namespace KMST.Purchase
open Growth

def hits (i : Input) (c : Site) (ps : List Parcel) :=
  ps.countP (fun p => p.test i c)

def units (p : Bool) : Nat := if p then 1 else 0

theorem hits_assign (i : Input) (tol : Rat) (c : Site) (seen : List Nat) (bs : List Part) :
    hits i c (assign i tol seen bs) =
      units (!(seen.any c.side) && discount i (bs.flatMap Part.nodes) c) := by
  induction bs generalizing seen with
  | nil => simp [hits,assign,units,discount]
  | cons b bs ih =>
    rw [assign]
    unfold hits at ih ⊢
    rw [List.countP_cons,ih,List.flatMap_cons]
    simp only [Parcel.test,Parcel.nodes,discount,List.any_append]
    have bits (x y z m : Bool) :
        units (!(x || y) && (!m && z)) + (if !x && (!m && y) then 1 else 0) =
          units (!x && (!m && (y || z))) := by
      cases x <;> cases y <;> cases z <;> cases m <;> rfl
    exact bits _ _ _ _

theorem hits_full {i : Input} {t : Tree} {h : Rat} (tree : Builds i.G t.vertices t.edges)
    (pos : 0 < h) (tol : Rat) (c : Site) :
    hits i c (packages i h tol t) = units (discount i t.vertices c) := by
  have eq : ((splitTree h t).flatMap Part.nodes).any c.side = t.vertices.any c.side := by
    rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
    simp only [(split_spec tree pos).2]
  rw [packages,hits_assign]
  simp [discount,eq]

def credits (i : Input) (ps : List Parcel) (T : Trace) :=
  total (fun p => mass T (p.test i)) ps

theorem add_credits (i : Input) (ps : List Parcel) (T : Trace) (c : Site) (d : Rat) :
    credits i ps ((c,d)::T) = (hits i c ps : Rat) * d + credits i ps T := by
  unfold credits hits
  simp only [mass_cons,total_add]
  have eq (xs : List Parcel) :
      total (fun p => if p.test i c then d else 0) xs =
        (xs.countP (fun p => p.test i c) : Rat) * d := by
    induction xs with
    | nil => simp [total,Rat.zero_mul]
    | cons b bs ih =>
      rw [total,ih,List.countP_cons,Rat.natCast_add]
      cases h : b.test i c <;> simp <;> grind
  rw [eq]

theorem credits_nil (i : Input) (ps : List Parcel) : credits i ps [] = 0 :=
  total_zero (fun _ _ => rfl)

theorem quotes_credit (i : Input) (ps : List Parcel) :
    total Piece.credit (quotes i ps) = credits i ps (run i).trace :=
  total_map _ _ _

theorem credits_eq {i : Input} {t : Tree} {h : Rat} (tree : Builds i.G t.vertices t.edges)
    (pos : 0 < h) (tol : Rat) :
    mass (run i).trace (discount i t.vertices) =
      total Piece.credit (quotes i (packages i h tol t)) := by
  rw [quotes_credit]
  generalize (run i).trace = T
  induction T with
  | nil => exact (credits_nil _ _).symm
  | cons pair T ih =>
    obtain ⟨c,d⟩ := pair
    rw [add_credits,hits_full tree pos,mass_cons,ih]
    cases discount i t.vertices c <;> simp [units,Rat.zero_mul,Rat.one_mul]

theorem credits_le {i : Input} {T : Trace} {ps : List Parcel}
    (nn : Nonneg T) (unique : ∀ c, hits i c ps ≤ 1) :
    credits i ps T ≤ mass T (discount i (ps.flatMap Parcel.nodes)) := by
  induction T with
  | nil => rw [credits_nil];exact Rat.le_refl
  | cons pair T ih =>
    obtain ⟨c,d⟩ := pair
    obtain ⟨pos,tail⟩ := List.forall_mem_cons.mp nn
    change 0 ≤ d at pos
    have prev := ih tail
    rw [mass_cons,add_credits]
    by_cases zero : hits i c ps = 0
    · rw [zero];split <;> grind
    have count : hits i c ps = 1 := by have := unique c;omega
    obtain ⟨p,hp,yes⟩ := List.countP_pos_iff.mp (show 0 < hits i c ps by omega)
    obtain ⟨optional,seen⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).2
    obtain ⟨v,hv,hit⟩ := List.any_eq_true.mp seen
    have bound : discount i (ps.flatMap Parcel.nodes) c = true :=
      Bool.and_eq_true_iff.mpr ⟨optional,List.any_eq_true.mpr
        ⟨_,List.mem_flatMap.mpr ⟨_,hp,hv⟩,hit⟩⟩
    rw [count,bound];grind

theorem prefix_credit {i : Input} {t : Tree} {h tol : Rat} {ps : List Parcel}
    (tree : Builds i.G t.vertices t.edges) (pos : 0 < h)
    (hp : ps <+: sort i (packages i h tol t)) :
    total Piece.credit (quotes i ps) ≤ mass (run i).trace (discount i (ps.flatMap Parcel.nodes)) := by
  rw [quotes_credit]
  apply credits_le (run_spec i).1.dual.positive
  intro c
  have le : hits i c ps ≤ hits i c (sort i (packages i h tol t)) := hp.sublist.countP_le
  have eq : hits i c (sort i (packages i h tol t)) = hits i c (packages i h tol t) :=
    (sort_perm _ _).countP_eq _
  rw [eq,hits_full tree pos] at le
  unfold units at le;split at le <;> omega

end KMST.Purchase
