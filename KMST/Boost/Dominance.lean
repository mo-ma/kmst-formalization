import KMST.Boost.History

namespace KMST.Boost.Sync
open Growth Flow Augment
set_option autoImplicit false

local instance : Tuning := numerical
variable {i j : Input} {t u t' u' T U : Trace} {v a b d : Rat} {ss zs : List Site}
  {A X : List Nat} {S P : Nat → Bool} {w : Nat} {c q : Site} {n m : Nat}

structure Pairing (i j : Input) (v : Rat) : Prop extends Later i j v where
  valid : i.fixed ⊆ i.vertices

theorem Pairing.graph (p : Pairing i j v) : j.G = i.G := by
  obtain ⟨_,_,rfl⟩ := p.repriced;rfl
theorem Pairing.vertices (p : Pairing i j v) : j.vertices = i.vertices := by
  rw [Input.vertices,Input.vertices,p.graph]
theorem Pairing.fixed (p : Pairing i j v) : j.fixed = i.fixed := by
  obtain ⟨_,_,rfl⟩ := p.repriced;rfl
theorem Pairing.root (p : Pairing i j v) : j.root = i.root := by
  obtain ⟨_,_,rfl⟩ := p.repriced;rfl
theorem Pairing.pos (p : Pairing i j v) : 0 < 1+v := by have := p.nn;grind

structure Dominance (i j : Input) (v : Rat) (t u : Trace) : Prop where
  low : History i t
  high : History j u
  times : ∀ w ∈ i.vertices, height t w ≤ height u w
  fixed : mass u (meets j j.fixed) ≤ mass t (meets i i.fixed)
  charges : ∀ S, Closed j u S → ∀ A, i.fixed ⊆ A →
    mass u (spent A S) ≤ (1+v)*mass t (spent A S)

theorem initial (i j : Input) (v : Rat) : Dominance i j v [] [] :=
  ⟨empty _,empty _,fun _ _ => Rat.le_refl,Rat.le_refl,fun _ _ _ _ => by
    simp only [mass,total,Rat.mul_zero];exact Rat.le_refl⟩

theorem Dominance.change (h : Dominance i j v t u) (l : Equal t t') (r : Equal u u') :
    Dominance i j v t' u' := by
  refine ⟨h.low.change l,h.high.change r,?_,?_,?_⟩
  · intro w hw;rw [height,height,← l,← r];exact h.times w hw
  · rw [← r,← l];exact h.fixed
  · intro S cl A inc;rw [← r,← l];exact h.charges S ((r.closed _ _).mpr cl) A inc

theorem Dominance.closed (h : Dominance i j v t u) (p : Pairing i j v)
    (cl : Closed j u S) : Closed i t S := by
  intro e he reach
  obtain ⟨l,r⟩ := i.G.endpoints e he
  apply cl _ (by rw [p.graph];exact he)
  have := h.times _ (List.mem_range.mpr l)
  have := h.times _ (List.mem_range.mpr r)
  unfold heightSum at *
  grind

def Dry (i : Input) (t : Trace) (S : Nat → Bool) :=
  ∀ w ∈ i.vertices, S w = true → ¬ Available i t w

theorem Dry.away (dry : Dry i t S) (valid : i.fixed ⊆ i.vertices) : Away i.fixed S :=
  fun _ h => Bool.eq_false_iff.mpr (fun a => dry _ (valid h) a (.inl h))

theorem Dry.bound (dry : Dry i t S)
    (hw : w ∈ region i S) : i.price ≤ mass t (owner i w) := by
  obtain ⟨mem,hit⟩ := List.mem_filter.mp hw
  have x : ¬mass t (owner i w) < i.price := fun lo => dry w mem hit (.inr lo)
  grind

theorem capped (hist : History i t) (away : Away i.fixed S) (hw : w ∈ region i S) :
    mass t (owner i w) ≤ i.price := by
  obtain ⟨mem,hit⟩ := List.mem_filter.mp hw
  exact hist.cap _ mem (fun f => by rw [away _ f] at hit;contradiction)

theorem funded (p : Pairing i j v) (hi : History j u) (lo : History i t)
    (low : Closed i t S) (high : Closed j u S) (dry : Dry i t S)
    (inc : i.fixed ⊆ A) (avoid : Away A S) :
    mass u (spent A S) ≤ (1+v)*mass t (spent A S) := by
  have away : Away j.fixed S := fun w hw => avoid w (inc (by rwa [← p.fixed]))
  have root : i.root ∈ A := inc List.mem_cons_self
  rw [hi.amount high (by rw [p.root];exact root) avoid,lo.amount low root avoid,← total_mul]
  have eq : region j S = region i S := by rw [region,region,p.vertices]
  rw [eq]
  apply PrizeFlow.sum_le
  intro w hw
  have le := capped hi away (show w ∈ region j S by rwa [eq])
  rw [p.price] at le
  exact Rat.le_trans le
    (Rat.mul_le_mul_of_nonneg_left (dry.bound hw) (Rat.le_of_lt p.pos))

private theorem equality {xs : List Nat} {f g : Nat → Rat}
    (back : total g xs ≤ total f xs) (le : ∀ w ∈ xs, f w ≤ g w)
    (hw : w ∈ xs) : g w ≤ f w := by
  obtain ⟨ys,zs,rfl⟩ := List.append_of_mem hw
  have l := PrizeFlow.sum_le (f := f) (g := g) (xs := ys)
    (fun y hy => le y (List.mem_append_left _ hy))
  have r := PrizeFlow.sum_le (f := f) (g := g) (xs := zs)
    (fun y hy => le y (List.mem_append_right _ (List.mem_cons_of_mem _ hy)))
  rw [total_append,total_append,total,total] at back
  grind

theorem Dominance.dry (h : Dominance i j v t u) (p : Pairing i j v)
    (cl : Closed j u S) (ex : Dry j u S) : Dry i t S := by
  have valid : j.fixed ⊆ j.vertices := by rw [p.vertices,p.fixed];exact p.valid
  have away : Away i.fixed S := by rw [← p.fixed];exact ex.away valid
  have eq : region j S = region i S := by rw [region,region,p.vertices]
  have root : i.root ∈ i.fixed := List.mem_cons_self
  have bound := h.charges _ cl i.fixed (fun _ x => x)
  rw [h.high.amount cl (by rw [p.root];exact root) away,
    h.low.amount (h.closed p cl) root away,← total_mul,eq] at bound
  have le (w : Nat) (hw : w ∈ region i S) :
      (1+v)*mass t (owner i w) ≤ mass u (owner j w) := by
    have hi := ex.bound (show w ∈ region j S by rwa [eq])
    rw [p.price] at hi
    exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (capped h.low away hw)
      (Rat.le_of_lt p.pos)) hi
  intro w hw hit av
  have mem : w ∈ region i S := List.mem_filter.mpr ⟨hw,hit⟩
  have hi := ex.bound (show w ∈ region j S by rwa [eq])
  rw [p.price] at hi
  have paid := Rat.le_of_mul_le_mul_left (Rat.le_trans hi (equality bound le mem)) p.pos
  rcases av with fix|lt
  · rw [away _ fix] at hit;contradiction
  · grind

end KMST.Boost.Sync
