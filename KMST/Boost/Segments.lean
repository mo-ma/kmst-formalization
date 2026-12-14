import KMST.Boost.Links

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

def segment (i : Input) (k : Nat) (base seq : List Parcel) : Tree :=
  match Second.scan i k base seq with
  | none => ⟨[],[]⟩
  | some (ps,p) => Purchase.restore i (ps ++ [p]) (Moving.solve i ps p k) k

theorem scan_prefix
    (gap : Second.Opposite k (size (enabled i ps)) (size (enabled i (ps++xs)))) :
    ∃ pre p, Second.scan i k ps xs = some (ps++pre,p) ∧
      pre++[p] <+: xs ∧ Second.crossing i k (ps++pre) p := by
  induction xs generalizing ps with
  | nil => simp [Second.Opposite] at gap;omega
  | cons p xs ih =>
    rw [Second.scan]
    by_cases hit : Second.crossing i k ps p
    · rw [if_pos hit]
      exact ⟨[],p,by simp,⟨xs,rfl⟩,by simpa using hit⟩
    rw [if_neg hit]
    have rest : Second.Opposite k (size (enabled i (ps++[p])))
        (size (enabled i ((ps++[p])++xs))) := by
      rw [List.append_assoc,List.singleton_append]
      unfold Second.crossing at hit
      unfold Second.Opposite at *
      omega
    obtain ⟨pre,q,eq,⟨tail,pr⟩,yes⟩ := ih rest
    rw [List.append_assoc,List.singleton_append] at eq yes
    exact ⟨p::pre,q,eq,⟨tail,by simp only [List.cons_append,pr]⟩,yes⟩

def excess (i : Input) (k : Nat) (B : Rat) := First.value i k - threshold B

theorem Setup.segment (h : Setup i B k) (safe : Safe i B (ps++xs))
    (ready : Ready i ps xs (excess i k B-loss B))
    (gap : Second.Opposite k (size (enabled i ps)) (size (enabled i (ps++xs)))) :
    Output i B k (Boost.segment i k ps xs) := by
  obtain ⟨pre,p,eq,pr,hit⟩ := scan_prefix gap
  have sub : (ps++pre)++[p] ⊆ ps++xs := by
    rw [List.append_assoc]
    intro z hz
    exact List.mem_append.mpr ((List.mem_append.mp hz).imp id (fun g => pr.mem g))
  rw [Boost.segment,eq]
  exact h.restore (safe.sub sub) (ready _ ((List.prefix_append _ _).trans pr)) hit

theorem Setup.loss_nn (h : Setup i B k) : 0 ≤ loss B := by
  have := h.hpos
  unfold loss
  grind

def single (i : Input) (k : Nat) (ps : List Parcel) : Tree :=
  segment i k [] (order (net i []) ps)

theorem Setup.single (h : Setup i B k) (safe : Safe i B ps) (ok : Owned i ps)
    (low : excess i k B ≤ 0) (paid : excess i k B ≤ gain i ps)
    (gap : Second.Opposite k (size i) (size (enabled i ps))) :
    Output i B k (Boost.single i k ps) := by
  have lp := h.loss_nn
  apply h.segment
  · rw [List.nil_append]
    exact safe.perm (perm _ _)
  · exact stage_full ok (by rw [gain_nil];grind) (by rw [List.nil_append];grind)
  · have off : size (enabled i []) = size i := by rw [size,off_pruned];rfl
    rwa [off,List.nil_append,enabled_perm i (perm _ _)]

end KMST.Boost
