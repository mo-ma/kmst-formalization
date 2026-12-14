import KMST.Boost.Minimum

namespace KMST.Boost
open Growth Purchase First
set_option autoImplicit false
local instance : Tuning := numerical

variable {i : Input} {ps ds ls rs fixed moving xs ys : List Parcel} {p : Parcel}
  {B x b r H L : Rat} {k : Nat} {T : Trace} {t : Tree}

variable {O : Tree} {vs vs' us : List Nat} {P Q es : List Edge} {G : Graph} {arc : Arc} {j : Input} {v : Rat}

/-- Each later growth component contains or misses each earlier component. -/
def Stable (T : Trace) (f : Nat → Bool) :=
  ∀ a ∈ T, ∀ u w, a.1.side u = true → a.1.side w = true → f u = f w

def Hierarchy : Trace → Prop
  | [] => True
  | (c,_)::T => Stable T c.side ∧ Hierarchy T

def Coarser (T : Trace) (s : State) :=
  ∀ a ∈ T, ∀ u w, a.1.side u = true → a.1.side w = true → s.color u = s.color w

variable {s : State} {f g : Nat → Bool}

theorem add_sites (old : Hierarchy T) (ok : Coarser T s) (ws : List Nat) (d : Rat) :
    let more := extend T (ws.map (site s)) d
    Hierarchy more ∧ Coarser more s := by
  induction ws with
  | nil => exact ⟨old,ok⟩
  | cons w ws ih =>
    obtain ⟨hier,same⟩ := ih
    dsimp only [extend,List.map_cons,List.cons_append,Hierarchy]
    refine ⟨⟨?_,hier⟩,?_⟩
    · intro a ha u v hu hv
      simp only [site,same a ha u v hu hv]
    · intro a ha u v hu hv
      rcases List.mem_cons.mp ha with rfl|mem
      · exact (eq_of_beq hu).trans (eq_of_beq hv).symm
      · exact same a mem u v hu hv

theorem hierarchy (i : Input) : Hierarchy (run i).trace := by
  have aux (n : Nat) (s : State) (old : Hierarchy s.trace) (ok : Coarser s.trace s) :
      Hierarchy (iterate i n s).trace := by
    induction n generalizing s with
    | zero => exact old
    | succ n ih =>
      rw [iterate];split
      · exact old
      · next b _ =>
        obtain ⟨hier,same⟩ := add_sites old ok (leaders i s) b.time
        apply ih _ hier
        intro a ha u w hu hw
        have eq := same a ha u w hu hw
        simp only [step]
        cases b.item <;> simp [recolor,eq]
  exact aux _ initial trivial (by intro a ha;cases ha)

theorem Stable.and (h : Stable T f) (k : Stable T g) : Stable T (fun u => f u && g u) :=
  fun a ha u w x y => by dsimp only;rw [h a ha u w x y,k a ha u w x y]

theorem Stable.not (h : Stable T f) : Stable T (fun u => !f u) :=
  fun a ha u w x y => by dsimp only;rw [h a ha u w x y]

end KMST.Boost
