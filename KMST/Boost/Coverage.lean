import KMST.Boost.Selection
import KMST.Moving.Solve

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r loss H L : Rat} {k : Nat} {T : Trace} {t : Tree}

def mark (i : Input) (ps : List Parcel) := discount i (ps.flatMap Parcel.nodes)
def credit (i : Input) (ps : List Parcel) := mass (run i).trace (mark i ps)
def fee (p : Parcel) := (p.part.cost+p.link.weight)/2
def gain (i : Input) (ps : List Parcel) := credit i ps-total fee ps
def residual (i : Input) (ps : List Parcel) (T : Trace) :=
  T.filter (fun x => !(mark i ps x.1))
def net (i : Input) (ps : List Parcel) (p : Parcel) :=
  mass (residual i ps (run i).trace) (p.test i) - fee p

def Unique (i : Input) (ps : List Parcel) := ∀ c, hits i c ps ≤ 1
def Owned (i : Input) (ps : List Parcel) := ∀ c, hits i c ps = units (mark i ps c)

theorem fee_eq (i : Input) (ps : List Parcel) :
    total Piece.bill (quotes i ps) = 2 * total fee ps := by
  induction ps with
  | nil => exact (Rat.mul_zero _).symm
  | cons p ps ih =>
    rw [show quotes i (p::ps) = p.quote i :: quotes i ps from rfl,total,total,ih]
    unfold Piece.bill Parcel.quote fee
    simp only;grind

theorem mark_add (i : Input) (ps ds : List Parcel) (c : Site) :
    mark i (ps++ds) c = (mark i ps c || mark i ds c) := by
  simp only [mark,discount,List.flatMap_append,List.any_append]
  cases mandatory i c <;> simp

theorem credit_add (i : Input) (ps ds : List Parcel) (T : Trace) :
    mass T (mark i (ps++ds)) =
      mass T (mark i ps)+mass (residual i ps T) (mark i ds) := by
  induction T with
  | nil => simp [mass,total,residual,Rat.add_zero]
  | cons a T ih =>
    obtain ⟨c,v⟩ := a
    rw [mass_cons,mass_cons,mark_add,ih]
    simp only [residual,List.filter_cons]
    cases mark i ps c <;> cases g : mark i ds c <;> simp [mass_cons,g] <;> grind

theorem Unique.sub (h : Unique i ps) (perm : ls.Perm ps) (pre : ds <+: ls) : Unique i ds := by
  intro c
  have le : hits i c ds ≤ hits i c ls := pre.sublist.countP_le
  exact Nat.le_trans le (by unfold hits;rw [perm.countP_eq];exact h c)

theorem Owned.unique (h : Owned i ps) : Unique i ps := by
  intro c;rw [h];unfold units;split <;> decide

theorem Owned.sum (h : Owned i ps) (T : Trace) :
    credits i ps T = mass T (mark i ps) := by
  induction T with
  | nil => exact credits_nil _ _
  | cons a T ih =>
    obtain ⟨c,v⟩ := a
    rw [add_credits,mass_cons,h,ih]
    cases mark i ps c <;> simp [units,Rat.zero_mul,Rat.one_mul]

theorem net_eq (i : Input) (ps ds : List Parcel) :
    total (net i ps) ds = credits i ds (residual i ps (run i).trace)-total fee ds :=
  total_sub _ _ _

theorem gain_add (h : Owned i ds) (ps : List Parcel) :
    gain i (ps++ds) = gain i ps+total (net i ps) ds := by
  rw [net_eq,h.sum]
  unfold gain credit
  rw [total_append,credit_add]
  grind

theorem gain_lower (h : Unique i ds) (ps : List Parcel) :
    gain i ps+total (net i ps) ds ≤ gain i (ps++ds) := by
  have clean : Nonneg (residual i ps (run i).trace) :=
    fun _ hx => (run_spec i).1.dual.positive _ (List.mem_filter.mp hx).1
  have le := credits_le clean h
  rw [net_eq]
  unfold gain credit
  rw [total_append,credit_add,mark]
  unfold mark
  grind

theorem gain_nil (i : Input) : gain i [] = 0 := by
  have e : credit i [] = 0 := by
    apply total_zero
    intro a _
    simp [term,mark,discount]
  rw [gain,e,total,Rat.sub_self]

theorem gain_full (h : Owned i ps) : total (net i []) ps = gain i ps := by
  have he := gain_add h []
  rw [gain_nil,List.nil_append,Rat.zero_add] at he
  exact he.symm

theorem gain_perm (i : Input) (h : ps.Perm ds) : gain i ps = gain i ds := by
  have hm : mark i ps = mark i ds := by
    funext c
    simp only [mark,discount,List.any_flatMap]
    have e : ps.any (fun p => p.nodes.any c.side) = ds.any (fun p => p.nodes.any c.side) := by
      rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
      simp only [h.mem_iff]
    rw [e]
  unfold gain credit
  rw [hm,total_perm fee h]

theorem net_paid (i : Input) (ps : List Parcel) (p : Parcel) :
    -fee p ≤ net i ps p := by
  have clean : Nonneg (residual i ps (run i).trace) :=
    fun _ hx => (run_spec i).1.dual.positive _ (List.mem_filter.mp hx).1
  have := mass_nonneg clean (p.test i)
  unfold net;grind

theorem net_total (h : Owned i ds) (ps : List Parcel) :
    gain i ds - (gain i ps + total fee ps) ≤ total (net i ps) ds := by
  have le : credit i ds ≤ credit i (ps++ds) := by
    apply mass_mono (run_spec i).1.dual.positive
    intro q _ hit
    rw [mark_add,hit,Bool.or_true]
  have eq := gain_add h ps
  unfold gain at *
  rw [total_append] at eq
  grind

theorem pieces_owned (tree : Builds i.G t.vertices t.edges)
    (short : Short i (rho explicit B)) (pos : 0 < KMST.h explicit B) :
    Owned i (pieces i B t) := by
  intro c
  have cover := (packages_spec tree short pos).2.1
  have eq : ((pieces i B t).flatMap Parcel.nodes).any c.side = t.vertices.any c.side := by
    rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
    simp only [pieces,cover]
  rw [mark,discount,eq,pieces,hits_full tree pos]
  rfl

end KMST.Boost
