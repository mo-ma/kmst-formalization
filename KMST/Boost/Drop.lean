import KMST.Boost.Transport

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

theorem common_sub (i : Input) (vs us : List Nat) : common i us vs ⊆ vs :=
  fun _ h => (List.mem_filter.mp (List.mem_filter.mp h).1).1

theorem discount_sub {s : Site} (i : Input) (sub : us ⊆ vs)
    (yes : discount i us s = true) : discount i vs s = true := by
  obtain ⟨no,hit⟩ := Bool.and_eq_true_iff.mp yes
  obtain ⟨w,mem,h⟩ := List.any_eq_true.mp hit
  exact Bool.and_eq_true_iff.mpr ⟨no,List.any_eq_true.mpr ⟨_,sub mem,h⟩⟩

theorem discount_nr {s : Site} (i : Input) (yes : discount i us s = true) :
    nonroot i s = true := by
  have no := (Bool.and_eq_true_iff.mp yes).1
  cases eq : s.side i.root with
  | false => simp [nonroot,eq]
  | true =>
    have hm : mandatory i s = true :=
      List.any_eq_true.mpr ⟨_,List.mem_cons_self,eq⟩
    simp [hm] at no

theorem lost_credit (h : Instance i B k O) (vs : List Nat) :
    avoid i k vs + i.price*((extra i O.vertices vs).length:Rat) +
      mass (run i).trace (discount i (common i O.vertices vs)) ≤
        mass (run i).trace (meets i O.vertices) := by
  have tree := h.ready.optimal.1
  have d := (run_spec i).1.dual
  have late := late_bound d vs h.ready.fixed tree.tree.valid tree.tree.distinct
  rw [tree.quota] at late
  have cut := mass_split (run i).trace (discount i vs) (meets i O.vertices)
  have paid : mass (run i).trace (discount i (common i O.vertices vs)) ≤
      mass (run i).trace (fun s => discount i vs s && meets i O.vertices s) := by
    apply mass_mono d.positive
    intro x _ hx
    have nr := discount_nr i hx
    have inc := discount_sub i (common_sub i vs O.vertices) hx
    obtain ⟨w,mem,side⟩ := List.any_eq_true.mp (Bool.and_eq_true_iff.mp hx).2
    have inside : w ∈ O.vertices := of_decide_eq_true (List.mem_filter.mp mem).2
    exact Bool.and_eq_true_iff.mpr ⟨inc,Bool.and_eq_true_iff.mpr ⟨nr,
      List.any_eq_true.mpr ⟨w,inside,side⟩⟩⟩
  have eq : (fun s => !discount i vs s && meets i O.vertices s) =
      survives i O.vertices vs := by
    funext s
    exact Bool.and_comm _ _
  rw [eq] at cut
  unfold avoid First.value
  grind

theorem Instance.drop (h : Instance i B k O) (l : Later i j v) (vs : List Nat) :
    left j k B vs + (1+v)*missing i B O vs - delta j k B O ≤
      left j k B (common i O.vertices vs) := by
  have raw : avoid j k vs + j.price*((extra i O.vertices vs).length:Rat) +
      mass (run j).trace (discount j (common i O.vertices vs)) ≤
        mass (run j).trace (meets j O.vertices) := by
    obtain ⟨p,x,rfl⟩ := l.repriced
    exact lost_credit (h.atPoint p x) vs
  have paid := assigned_funds (run_spec i).1.dual (us := extra i O.vertices vs) (by
    intro w hw
    obtain ⟨index,_,out⟩ := (extra_spec _ _ _ _).mp hw
    exact ⟨index,fun f => out (h.ready.fixed f)⟩)
  have := Rat.mul_le_mul_of_nonneg_left paid (show 0 ≤ 1+v by have := l.nn;grind)
  rw [l.price] at raw
  apply Rat.le_of_mul_le_mul_right _ h.setup.unit
  have neg (f m d D : Rat) : (f+m-d)*D = f*D+m*D-d*D := by grind
  have nz : unitCost B ≠ 0 := by have := h.setup.unit;grind
  unfold left missing funds delta
  rw [neg,Rat.mul_assoc (1+v),Rat.div_mul_cancel nz,Rat.div_mul_cancel nz,
    Rat.div_mul_cancel nz,Rat.div_mul_cancel nz]
  unfold avoid at *
  grind

end KMST.Boost
