import KMSTRAM.Boost.Cross

namespace KMST.RAM
open Growth Param
set_option autoImplicit false
local instance : Tuning := numerical

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i g u : ι → Input} {k n : ι → Nat} {B U z q t v : ι → Rat}
  {b : ι → Bool} {r : ι → Search.Result} {a f : ι → Tree}
  {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel} {vs : ι → List Nat}

open Purchase

theorem Fast.orderBy {w : ι → Parcel → Rat}
    (xs : Fast src x (fun j => row parcel (ps j))) (s : Space src x)
    (vals : Fraction (fun m : Slots ps => src m.1)
      (fun m => .pair (x m.1) (parcel (item ps m))) (fun m => w m.1 (item ps m))) :
    Fast src x (fun j => row parcel (Boost.order (w j) (ps j))) := by
  have test := Decides.priceLE (.const _ _ 0) vals
  have len := xs.len s
  have l := xs.filter len (fun j p => decide (0 ≤ w j p)) (test.congr (by simp))
  have r := xs.filter len (fun j p => !decide (0 ≤ w j p)) (test.neg.congr (by simp))
  exact l.dappend r s

theorem Problem.netEach (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (base : Fast src x (fun j => row parcel (ps j))) (ok : ∀ j, Checked (i j) (ps j))
    (seq : Fast src x (fun j => row parcel (ds j))) (good : ∀ j, Checked (i j) (ds j)) :
    Fraction (fun m : Slots ds => src m.1)
      (fun m => .pair (x m.1) (parcel (item ds m)))
      (fun m => Boost.net (i m.1) (ps m.1) (item ds m)) := by
  let ix (m : Slots ds) := m.1
  have arg := Fast.id (fun m : Slots ds => src m.1) (fun m => .pair (x m.1) (parcel (item ds m)))
  have sub := (h.pull ix).comp arg.fst (seq.slots h.space)
  exact sub.net (fun m => valid m.1) (arg.fst.comp (base.pull ix)) (fun m => ok m.1)
    arg.snd (fun m => good m.1 _ (item_mem ds m))

theorem Problem.sortByScore (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (threshold : Fraction src x v)
    (base : Fast src x (fun j => row parcel (ps j))) (ok : ∀ j, Checked (i j) (ps j))
    (seq : Fast src x (fun j => row parcel (ds j))) (good : ∀ j, Checked (i j) (ds j)) :
    Fast src x (fun j => row parcel (Boost.order
      (Boost.score (v j) (Boost.gain (i j) (ps j)) (Boost.net (i j) []) (Boost.net (i j) (ps j)))
      (ds j))) := by
  let ix (m : Slots ds) := m.1
  have arg := Fast.id (fun m : Slots ds => src m.1) (fun m => .pair (x m.1) (parcel (item ds m)))
  have x' := (threshold.pull ix).comp arg.fst
  have gain := ((h.gain valid base ok).pull ix).comp arg.fst
  have f := h.netEach valid (Fast.nil _ _ parcel) (by intro j p hp;cases hp) seq good
  have q := h.netEach valid base ok seq good
  exact seq.orderBy h.space ((x'.mul q).add ((gain.sub x').mul f))

theorem Problem.splitParts (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (threshold : Fraction src x v)
    (base : Fast src x (fun j => row parcel (ps j))) (ok : ∀ j, Checked (i j) (ps j))
    (seq : Fast src x (fun j => row parcel (ds j))) (good : ∀ j, Checked (i j) (ds j)) :
    Fast src x (fun j =>
      let pair := Boost.parts (i j) (v j) (ps j) (ds j)
      .pair (row parcel pair.1) (row parcel pair.2)) := by
  have sorted := h.sortByScore valid threshold base ok seq good
  have c := h.crossCount valid threshold sorted (fun j p hp =>
    good j p ((Boost.perm _ _).mem_iff.mp hp))
  have l := sorted.take c.run (sorted.len h.space)
  have r := sorted.drop c.run c.bound (fun _ => crossingCount_le _ _ _)
  refine (l.pair r).congr ?_
  intro j
  simp only [Boost.parts,Boost.select,split_eq]

theorem checked_split {g : Input} {p d : List Parcel} (ok : Checked g d) (v : Rat) :
    let pair := Boost.parts g v p d
    Checked g pair.1 ∧ Checked g pair.2 := by
  simp only [Boost.parts,Boost.select,split_eq]
  exact ⟨fun c hc => ok c ((Boost.perm _ _).mem_iff.mp (List.take_subset _ _ hc)),
    fun c hc => ok c ((Boost.perm _ _).mem_iff.mp (List.drop_subset _ _ hc))⟩

end KMST.RAM
