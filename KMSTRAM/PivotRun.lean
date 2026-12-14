import KMSTRAM.Generate

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.RAM
open Growth Support Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {α β : Type} {enc : α → Data} {cs : ι → List (Column α)}
  {a b : ι → Column α} {ds : ι → List (Weight (Column α))}
  {xs : ι → List (Weight α)} {fs : ι → List (α → Rat)} {m l : ι → Nat}

def col (enc : α → Data) (c : Column α) := Data.pair (enc c.src) (row fraction c.vec)
def picked (enc : α → Data) (p : Column α × List (Column α)) :=
  Data.pair (col enc p.1) (row (col enc) p.2)

theorem Fast.colHead (data : Fast src x (fun j => col enc (a j))) (s : Space src x) :
    Fraction src x (fun j => Support.head (a j)) :=
  ((data.snd.getD (Fast.const _ _ 0) (data.snd.len s) (a := fun _ => 0) (Fast.fixed _ _ _)).congr
    (by intro j;rw [Support.head,List.headD_eq_getD])).price s

theorem Fast.pivot (list : Fast src x (fun j => row (col enc) (cs j))) (s : Space src x) :
    Fast src x (fun j => optional (picked enc) (Support.pivot (cs j))) := by
  let ix (m : Slots cs) := m.1
  let tail (m : Slots cs) := Support.pivot (after cs m)
  let env (m : Slots cs) := Data.pair (x m.1) (.pair (row (col enc) (item cs m :: after cs m))
    (optional (picked enc) (tail m)))
  have arg := Fast.id (fun m : Slots cs => src m.1) env
  have sub := Fast.id (fun m : Slots cs => src m.1) (fun m => .pair (x m.1) (col enc (item cs m)))
  have head := arg.snd.fst.uncons.fst
  have test := (Decides.priceEq (sub.snd.colHead (list.slots s)) (Fraction.const _ _ 0)).comp
    (arg.fst.pair head)
  have left := arg.snd.snd.optMap (picked enc) (fun m z => (z.1,item cs m :: z.2)) (by
    let jj (u : Present tail) := u.val
    have val := Fast.id (fun u : Present tail => src u.val.1)
      (fun u => .pair (env u.val) (picked enc (payloadOf tail u)))
    have len : Bound (fun u : Present tail => src u.val.1) (fun u => (payloadOf tail u).2.length) := by
      refine ((list.len s).after.pull jj).mono ?_
      intro u
      have eq := (pivot_spec (p := (payloadOf tail u).1) (ys := (payloadOf tail u).2)
        (payload_eq tail u)).2.length_eq
      rw [List.length_cons] at eq
      exact Nat.le_of_succ_le (Nat.le_of_eq eq)
    exact val.snd.fst.pair ((val.fst.comp (head.pull jj)).cons val.snd.snd len))
  have right : Fast (fun m : Slots cs => src m.1) env
      (fun m => picked enc (item cs m,after cs m)) := arg.snd.fst.uncons
  refine list.suffix (list.len s) (fun _ cols => optional (picked enc) (Support.pivot cols))
    (Fast.fixed _ _ (optional (picked enc) none)) ?_
  exact (test.select (optional (picked enc)) left right.some).congr
    (by intro m;rfl)

theorem Fast.reduceCol (piv : Fast src x (fun j => col enc (a j)))
    (cur : Fast src x (fun j => col enc (b j))) (s : Space src x) :
    Fast src x (fun j => col (col enc) (Support.reduce (a j) (b j))) := by
  have p := piv.colHead s
  have q := cur.colHead s
  refine cur.pair ((cur.snd.restList s).zipWith (piv.snd.restList s) s (fun _ => fraction)
    (fun j b' a' => b' - a' / Support.head (a j) * Support.head (b j)) ?_)
  intro κ ix env u v base space data value _ _
  have product := ((value.price space).div ((p.pull ix).comp base)).mul ((q.pull ix).comp base)
  exact ((data.price space).sub product).run

end KMST.RAM
