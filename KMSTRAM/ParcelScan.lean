import KMSTRAM.Credits

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {u : ι → Input} {B z q : ι → Rat} {b : ι → Bool} {r : ι → Search.Result}
  {a : ι → Tree} {ps ds : ι → List Purchase.Parcel} {c : ι → Purchase.Parcel}

open Second Purchase

theorem Decides.opposite {a b : ι → Nat} (quota : Fast src x (fun j => .atom (k j)))
    (l : Fast src x (fun j => .atom (a j))) (r : Fast src x (fun j => .atom (b j))) :
    Decides src x (fun j => Opposite (k j) (a j) (b j)) :=
  ((Decides.lt l quota).and (Decides.le quota r)).or ((Decides.lt r quota).and (Decides.le quota l))

def adjacent (ds ps : List Parcel) := ps.mapIdx (fun j p => (ds ++ ps.take j,p))
def adjacency (a : List Parcel × Parcel) := Data.pair (row parcel a.1) (parcel a.2)

theorem scan_eq (a : Input) (k : Nat) (ds ps : List Parcel) :
    Second.scan a k ds ps = (adjacent ds ps).find? (fun u => decide (crossing a k u.1 u.2)) := by
  induction ps generalizing ds with
  | nil => rfl
  | cons p ps ih =>
    rw [Second.scan,ih]
    simp only [adjacent,List.mapIdx_cons,List.take_zero,List.append_nil,List.find?_cons,
      List.take_succ_cons,List.append_assoc,List.singleton_append]
    by_cases hit : crossing a k ds p <;> simp [hit]

theorem Fast.adjacent (list : Fast src x (fun j => row parcel (ps j))) (s : Space src x) :
    Fast src x (fun j => row adjacency (RAM.adjacent [] (ps j))) := by
  let ix (m : Slots ps) := m.1
  have arg := Fast.id (fun m : Slots ps => src m.1) (indexed x parcel ps)
  have len := list.len s
  have earlier := (arg.fst.fst.comp (list.pull ix)).take arg.snd (len.pull ix)
  have all := list.mapIdx len adjacency (fun j m p => ((ps j).take m,p)) (earlier.pair arg.fst.snd)
  exact all.congr (by simp [RAM.adjacent])

theorem Fast.addParcel (list : Fast src x (fun j => row parcel (ps j)))
    (key : Fast src x (fun j => parcel (c j))) (s : Space src x) :
    Fast src x (fun j => row parcel (ps j ++ [c j])) :=
  list.append (list.len s) (Fast.single (a := c) (e := parcel) key) (Bound.const _ 1)

theorem Problem.crossing (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (list : Fast src x (fun j => row parcel (ps j)))
    (key : Fast src x (fun j => parcel (c j))) :
    Decides src x (fun j => Second.crossing (i j) (k j) (ps j) (c j)) := by
  have left := (h.enabled list).size valid
  have right := (h.enabled (list.addParcel key h.space)).size valid
  exact Decides.opposite quota.run left.run right.run

theorem Problem.scan (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (list : Fast src x (fun j => row parcel (ps j))) :
    Fast src x (fun j => optional adjacency (Second.scan (i j) (k j) [] (ps j))) := by
  let l j := adjacent [] (ps j)
  let ix (m : Slots l) := m.1
  have pairs := list.adjacent h.space
  have arg := Fast.id (fun m : Slots l => src m.1) (fun m => .pair (x m.1) (adjacency (item l m)))
  have sub := (h.pull ix).comp arg.fst (pairs.slots h.space)
  have test := sub.crossing (fun m => valid m.1) ((quota.pull ix).comp arg.fst) arg.snd.fst arg.snd.snd
  have hit := pairs.find (pairs.len h.space) (fun j a =>
    decide (Second.crossing (i j) (k j) a.1 a.2)) (test.congr (by simp [ix,l]))
  exact hit.congr (by intro j;rw [scan_eq])

end KMST.RAM
