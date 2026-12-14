import KMSTRAM.Multiply

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

def qr (n d : Nat) := Data.pair (wide (n/d)) (wide (n%d))

def brought (n d : Nat) := 2*(n/2%d)+n%2

theorem next_div {n d : Nat} (pos : 0 < d) :
    (if brought n d < d then Data.pair (wide (2*(n/2/d))) (wide (brought n d))
    else .pair (wide (2*(n/2/d)+1)) (wide (brought n d-d))) = qr n d := by
  have eq := Nat.mod_add_div (n/2) d
  have small := Nat.mod_lt (n/2) pos
  have mul : d*(2*(n/2/d)) = 2*(d*(n/2/d)) := Nat.mul_left_comm _ _ _
  unfold qr brought
  split
  · next h =>
    have p : n/d = 2*(n/2/d) ∧ n%d = 2*(n/2%d)+n%2 :=
      (Nat.div_mod_unique pos).mpr ⟨by omega,h⟩
    rw [p.1,p.2]
  · next h =>
    have p : n/d = 2*(n/2/d)+1 ∧ n%d = 2*(n/2%d)+n%2-d :=
      (Nat.div_mod_unique pos).mpr ⟨by rw [Nat.mul_succ];omega,by omega⟩
    rw [p.1,p.2]

variable {ι : Type} {src : ι → List Nat} {x : ι → Data} {a b : ι → Nat}

theorem Fast.divstep (l : Fast src x (fun i => wide (a i)))
    (r : Fast src x (fun i => wide (b i))) (prev : Fast src x (fun i => qr (a i/2) (b i)))
    (ca : Bound src (fun i => RAM.width (a i))) (cb : Bound src (fun i => RAM.width (b i)))
    (pos : ∀ i, 0 < b i) : Fast src x (fun i => qr (a i) (b i)) := by
  unfold qr at prev
  have q : Bound src (fun i => RAM.width (a i/2/b i)) :=
    ca.smaller (fun _ => Nat.le_trans (Nat.div_le_self _ _) (Nat.div_le_self _ _))
  have m : Bound src (fun i => RAM.width (a i/2%b i)) :=
    cb.smaller (fun i => Nat.le_of_lt (Nat.mod_lt _ (pos i)))
  have num : Fast src x (fun i => wide (brought (a i) (b i))) :=
    prev.snd.push l.halfLow.fst m (fun _ => Nat.mod_lt _ (by decide))
  have size : Bound src (fun i => RAM.width (brought (a i) (b i))) := by
    have fit : Bound src (fun i => RAM.width (a i%2)) :=
      ca.smaller (fun _ => Nat.mod_le _ _)
    exact ((Bound.const _ (RAM.width 2)).width_mul m).width_plus fit
  have flag := num.less r size cb
  have small := (prev.fst.double q).pair num
  have big := (prev.fst.push (Fast.const _ _ 1) q (fun _ => by decide)).pair
    (num.diff r size cb)
  refine (flag.choose big small).congr ?_
  intro i
  have eq := next_div (n := a i) (pos i)
  by_cases h : brought (a i) (b i) < b i <;> simpa [h] using eq

theorem Fast.divMod (l : Fast src x (fun i => wide (a i)))
    (r : Fast src x (fun i => wide (b i)))
    (ca : Bound src (fun i => RAM.width (a i))) (cb : Bound src (fun i => RAM.width (b i)))
    (pos : ∀ i, 0 < b i) : Fast src x (fun i => qr (a i) (b i)) := by
  refine l.byDigits ca _root_.id (fun i n => qr n (b i))
    ((Fast.fixed _ _ (.pair (wide 0) (wide 0))).congr (by simp [qr])) ?_
  let ix (j : Positions a) := j.1
  have env := Fast.id (fun j : Positions a => src j.1) (fun j =>
    .pair (x j.1) (.pair (wide (high a j)) (qr (high a j/2) (b j.1))))
  exact env.snd.fst.divstep (env.fst.comp (r.pull ix)) env.snd.snd
    ((ca.pull ix).smaller (high_le a)) (cb.pull ix) (fun j => pos j.1)

end KMST.RAM
