import KMST.Bit.Minors

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Bit
open Support

def Masses {α : Type} (n : Nat) (xs : List (Weight α)) :=
  ∃ d, 0 < d ∧ d ≤ 2^n ∧ ∀ x ∈ xs, On d n x.mass

variable {α β : Type} {xs : List (Weight α)} {n m l : Nat}

theorem Masses.mono (fit : Masses n xs) (le : n ≤ m) : Masses m xs := by
  obtain ⟨d,pos,cap,h⟩ := fit
  exact ⟨_,pos,Nat.le_trans cap (Nat.pow_le_pow_right (by decide) le),
    fun _ hx => (h _ hx).mono le⟩

theorem Masses.map (fit : Masses n xs) (f : α → β) :
    Masses n (xs.map (Weight.map f)) := by
  obtain ⟨d,pos,cap,h⟩ := fit
  refine ⟨_,pos,cap,?_⟩
  intro x hx
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
  exact h _ hy

theorem Masses.back {ds : List (Weight (Column α))} (fit : Masses n ds)
    (size : ds.length ≤ 2^l) {E : Nat} (pos : 0 < E) (le : E ≤ 2^m)
    {p : Column α} (pivot : On E m (head p))
    (all : ∀ x ∈ ds.map Weight.item, On E m (head x)) :
    Masses (n + (m+l+m+1))
      (⟨p.src,-(avg ds head / head p)⟩ :: ds.map (Weight.map Column.src)) := by
  obtain ⟨d,dp,cap,scale⟩ := fit
  have sum : On (d*E) (n+m+l) (avg ds head) := On.sum
    (fun w hw => (scale w hw).mul (all _ (List.mem_map.mpr ⟨_,hw,rfl⟩))) size
  have inv := (pivot.small pos le).inv
  have pay := sum.mul (On.self inv)
  have step : n+m+l+m+1 = n+(m+l+m+1) := by omega
  have big : d*E*((head p)⁻¹).den ≤ 2^(n+m+l+m+1) := by
    apply Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul cap le) inv.2)
    rw [← Nat.pow_add,← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [← step]
  refine ⟨_,Nat.mul_pos (Nat.mul_pos dp pos) ((head p)⁻¹).den_pos,big,?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl|mem
  · change On _ _ (-(avg ds head / head p))
    rw [Rat.div_def,show ∀ x : Rat, -x = 0-x by intro;grind]
    exact (On.zero _ _).minus pay
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
  exact (((scale _ hx).widen le).widen inv.2).mono (by omega)

def stepBits (n m l : Nat) := (n+m) + l + (n+m) + 1

variable {d b : Nat} {fs : List (α → Rat)} {cs : List (Column α)} {f : α → Rat}
  {p : Column α}

theorem minor_heads (r : Ready (f::fs) cs)
    (a : Minors d b n (f::fs) (cs.map Column.src)) :
    ∀ x ∈ cs, On (b*d) (n+m) (head x) := by
  intro x hx
  rw [r.head_eq hx]
  exact (a.entry List.mem_cons_self (List.mem_map.mpr ⟨_,hx,rfl⟩)).mono (Nat.le_add_right _ _)

theorem drop_minors (a : Minors d b n (f::fs) (cs.map Column.src)) :
    Minors d b n (fs.map (fun g x => g (Column.src x))) ((cs.map drop).map Column.src) := by
  have sub : Minors d b n fs (cs.map Column.src) :=
    a.sub (fun _ h => List.mem_cons_of_mem _ h) (List.Subset.refl _) (Nat.le_succ _)
  apply sub.pull
  simp [List.map_map,Function.comp_def,drop]

theorem reduce_minors (r : Ready (f::fs) (p::cs))
    (a : Minors d b n (f::fs) ((p::cs).map Column.src))
    (pos : 0 < d) (ne : head p ≠ 0) :
    ∃ c, Minors d c n (fs.map (adjusted f p)) ((cs.map (reduce p)).map Column.src) := by
  rw [List.map_cons] at a
  rw [r.head_eq List.mem_cons_self] at ne
  obtain ⟨c,sub⟩ := a.pivot pos ne
  have eq : fs.map (adjusted f p) =
      (fs.map (shear f p.src)).map (fun g x => g (Column.src x)) := by
    rw [List.map_map]
    rfl
  rw [eq]
  refine ⟨c,sub.pull ?_⟩
  simp [List.map_map,Function.comp_def,reduce]

theorem kernel_bits (r : Ready fs cs) (large : fs.length < cs.length)
    (len : cs.length ≤ 2^l) (pos : 0 < d) (le : d ≤ 2^m)
    (a : Minors d b n fs (cs.map Column.src)) :
    Masses (stepBits n m l * fs.length) (kernel fs.length cs) := by
  generalize eq : fs.length = k
  induction k generalizing α fs cs b with
  | zero =>
    cases cs with
    | nil => simp at large
    | cons x cs =>
      rw [kernel]
      refine ⟨1,Nat.zero_lt_one,Nat.pow_pos (by decide),?_⟩
      intro y hy
      rcases List.mem_cons.mp hy with rfl|mem
      · exact Param.Word.self 1
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp mem
      exact .zero _ _
  | succ k ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      have size := Nat.succ.inj eq
      rw [kernel,Nat.mul_succ]
      cases hit : pivot cs with
      | none =>
        have later := ih r.drop (by simp only [List.length_map];simp at large;omega)
          (by simpa only [List.length_map] using len) (drop_minors a) (by rw [List.length_map,size])
        exact (later.map Column.src).mono (Nat.le_add_right _ _)
      | some pair =>
        obtain ⟨p,ys⟩ := pair
        obtain ⟨ne,perm⟩ := pivot_spec hit
        have ok : Ready (f::fs) (p::ys) := fun x hx => r _ (perm.mem_iff.mp hx)
        have sub : Minors d b n (f::fs) ((p::ys).map Column.src) :=
          a.sub (List.Subset.refl _) (fun _ h => (perm.map Column.src).mem_iff.mp h) (Nat.le_refl _)
        obtain ⟨c,next⟩ := reduce_minors ok sub pos ne
        have mem := minor_heads (m := m) ok sub
        have pe := perm.length_eq
        rw [List.length_cons] at pe large
        have len' : (ys.map (reduce p)).length ≤ 2^l := by rw [List.length_map];omega
        have more : (fs.map (adjusted f p)).length < (ys.map (reduce p)).length := by
          rw [List.length_map,List.length_map];omega
        have keq : (fs.map (adjusted f p)).length = k := by rw [List.length_map,size]
        have later := ih ok.reduce more len' next keq
        have dep := kernel_spec ok.reduce more
        rw [keq] at dep
        have tail : ((kernel k (ys.map (reduce p))).map Weight.item).Perm ys := by
          simpa [List.map_map,Function.comp_def,reduce] using dep.perm
        have bound := tail.length_eq
        rw [List.length_map] at bound
        have scale : b*d ≤ 2^(n+m) := by rw [Nat.pow_add];exact Nat.mul_le_mul a.bound le
        exact later.back (by omega) (Nat.mul_pos a.pos pos) scale
          (mem _ List.mem_cons_self) (fun _ h => mem _ (List.mem_cons_of_mem _ (tail.mem_iff.mp h)))

theorem direction_bits {ys : List α} (fit : ∀ f ∈ fs, ∀ x ∈ ys, On d m (f x))
    (pos : 0 < d) (le : d ≤ 2^m) (large : fs.length < ys.length)
    (len : ys.length ≤ 2^l) :
    Masses (stepBits ((m+l)*fs.length) m l * fs.length) (direction fs ys) := by
  have r : Ready fs (ys.map (pack fs)) := by
    intro x hx
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
    rfl
  have minors := initial_minors (Nat.le_trans (Nat.le_of_lt large) len) fit
  apply kernel_bits r (by simpa using large) (by simpa using len) pos le
    (b := 1)
  simpa [pack,List.map_map,Function.comp_def] using minors

end KMST.Bit
