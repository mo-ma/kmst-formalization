import KMSTRAM.PivotRun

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

def eliminate (cs : List (Column α)) : List (Column (Column α)) :=
  match pivot cs with
  | none => cs.map Support.drop
  | Option.some (p,ys) => ys.map (Support.reduce p)

def restoreCoeffs (cs : List (Column α)) (ds : List (Weight (Column α))) :=
  let ws := ds.map (Weight.map Column.src)
  match pivot cs with
  | none => ws
  | Option.some (p,_) => ⟨p.src,-(avg ds Support.head / Support.head p)⟩ :: ws

theorem kernel_succ (cs : List (Column α)) (n : Nat) :
    kernel (n+1) cs = restoreCoeffs cs (kernel n (eliminate cs)) := by
  unfold restoreCoeffs eliminate
  rw [kernel]
  cases pivot cs with
  | none => rfl
  | some v => cases v;rfl

theorem Fast.eliminate (list : Fast src x (fun j => row (col enc) (cs j))) (s : Space src x) :
    Fast src x (fun j => row (col (col enc)) (RAM.eliminate (cs j))) := by
  let result j := Support.pivot (cs j)
  have arg := Fast.id (fun m : Slots cs => src m.1) (fun m => .pair (x m.1) (col enc (item cs m)))
  have drop := list.map (list.len s) (col (col enc)) (fun _ => Support.drop)
    (arg.snd.pair (arg.snd.snd.restList (list.slots s)))
  let inp (m : Present result) := Data.pair (x m.val) (picked enc (payloadOf result m))
  let ys (m : Present result) := (payloadOf result m).2
  have opt := list.pivot s
  have pick := Fast.id (fun m : Present result => src m.val) inp
  have rest := pick.snd.snd
  have val := Fast.id (fun m : Slots ys => src m.1.val)
    (fun m => .pair (inp m.1) (col enc (item ys m)))
  have room := opt.present s
  have reduced := rest.map (rest.len room) (col (col enc))
    (fun m => Support.reduce (payloadOf result m).1)
    (val.fst.snd.fst.reduceCol val.snd (rest.slots room))
  exact opt.byOption (fun j o => row (col (col enc)) (match o with
    | none => (cs j).map Support.drop
    | Option.some (p,ys) => ys.map (Support.reduce p))) drop reduced

theorem Fast.avgHead (list : Fast src x (fun j => row (weighted (col enc)) (ds j))) (s : Space src x) :
    Fraction src x (fun j => avg (ds j) Support.head) := by
  have arg := Fast.id (fun m : Slots ds => src m.1)
    (fun m => .pair (x m.1) (weighted (col enc) (item ds m)))
  have room := list.slots s
  exact list.total s (fun _ w => w.mass * Support.head w.item)
    ((arg.snd.snd.price room).mul (arg.snd.fst.colHead room)).run

theorem Fast.restoreCoeffs (list : Fast src x (fun j => row (col enc) (cs j)))
    (lower : Fast src x (fun j => row (weighted (col enc)) (ds j))) (s : Space src x) :
    Fast src x (fun j => row (weighted enc) (RAM.restoreCoeffs (cs j) (ds j))) := by
  let result j := Support.pivot (cs j)
  let ix (m : Present result) := m.val
  let inp (m : Present result) := Data.pair (x m.val) (picked enc (payloadOf result m))
  have arg := Fast.id (fun m : Slots ds => src m.1)
    (fun m => .pair (x m.1) (weighted (col enc) (item ds m)))
  have ws := lower.map (lower.len s) (weighted enc) (fun _ => Weight.map Column.src)
    (arg.snd.fst.fst.pair arg.snd.snd)
  have opt := list.pivot s
  have pick := Fast.id (fun m : Present result => src m.val) inp
  have room := opt.present s
  have val := (((lower.avgHead s).pull ix).comp pick.fst).div (pick.snd.fst.colHead room)
  have head := pick.snd.fst.fst.pair val.neg.run
  exact opt.byOption (fun j o => row (weighted enc)
    (match o with
    | none => (ds j).map (Weight.map Column.src)
    | Option.some (p,_) => ⟨p.src,-(avg (ds j) Support.head / Support.head p)⟩ ::
        (ds j).map (Weight.map Column.src))) ws
    (Fast.cons (a := fun m => (⟨(payloadOf result m).1.src,
      -(avg (ds m.val) Support.head / Support.head (payloadOf result m).1)⟩ : Weight α))
      head (pick.fst.comp (ws.pull ix)) ((ws.len s).pull ix))

end KMST.RAM
