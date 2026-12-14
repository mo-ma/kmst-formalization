import KMSTRAM.AllocSize

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.RAM
open Growth PrizeFlow Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {s u₁ : ι → Cash} {d : ι → Rat} {us vs : ι → List Nat} {v : ι → Nat}
  {E : ι → PrizeFlow.Set} {a : ι → Budget} {b : ι → Band} {bs : ι → List Band}
  {r : ι → Row} {rs : ι → List (Support.Weight Row)} {f : ι → PrizeFlow.Frame}
  {o : ι → Offer} {es : ι → List Edge} {e : ι → Edge}
  {z : ι → Alarm} {pop : ι → Population} {st : ι → PrizeFlow.State Population}

variable {as : ι → List History.Stage} {vs₁ : ι → List History.View} {vw : ι → History.View}
  {ws : ι → List History.Window} {w : ι → History.Window} {bal : ι → Nat → Rat}
  {op : ι → History.Operation} {stg : ι → History.Stage}
variable {ys : ι → List Reassignment.Row} {ar : ι → Reassignment.Row} {m : ι → Nat}

theorem Fast.give {a : ι → Amount}
    (data : Fast src x (fun j => Amount.data (n j) (a j)))
    (req : Fast src x (fun j => demand (n j) (ar j))) (room : Space src x)
    (ord : Bound src n) (ok : ∀ j, (ar j).id < n j) :
    Fraction src x (fun j => (a j).pay (ar j)) := by
  have left := data.fst.price room
  have used := (data.snd.heightAt ord req.fst ok).price room
  have ratio := ((req.snd.fst.price room).sub used).div (req.snd.snd.fst.price room)
  exact ((Decides.priceLE left ratio).select fraction left.run ratio.run).price room

theorem Fast.payStep {a : ι → Amount}
    (data : Fast src x (fun j => Amount.data (n j) (a j)))
    (req : Fast src x (fun j => demand (n j) (ar j))) (room : Space src x)
    (ord : Counter src x n) (ok : ∀ j, (ar j).id < n j) :
    Fast src x (fun j => Amount.data (n j) ((a j).advance (ar j))) := by
  let vs j := List.range (n j)
  let ix (m : Slots vs) := m.1
  have pay := data.give req room ord.bound ok
  have list := ord.run.range ord.bound
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have sub := list.slots room
  have valid (m : Slots vs) := List.mem_range.mp (item_mem vs m)
  have old := ((arg.fst.comp (data.snd.pull ix)).heightAt (ord.bound.pull ix) arg.snd valid).price sub
  have rate := ((arg.fst.comp (req.snd.snd.snd.pull ix)).heightAt (ord.bound.pull ix) arg.snd valid).price sub
  have next := old.add (((pay.pull ix).comp arg.fst).mul rate)
  exact ((data.fst.price room).sub pay).run.pair (list.map (list.len room) fraction
    (fun j => ((a j).advance (ar j)).used) next.run)

theorem Fast.payAt (list : Fast src x (fun j => row (demand (n j)) (ys j)))
    (room : Space src x) (ord : Counter src x n) (ok : ∀ j, ∀ a ∈ ys j, a.id < n j)
    (lt : ∀ j, k j < (ys j).length) :
    Fast src (fun j => Amount.state (n j) (x j) (ys j) (k j))
        (fun j => Amount.state (n j) (x j) (ys j) (k j+1)) ∧
      Fast src (fun j => Amount.state (n j) (x j) (ys j) (k j))
        (fun j => weighted Data.atom
          ⟨((ys j)[k j]'(lt j)).id,(Amount.current (ys j) (k j)).pay ((ys j)[k j]'(lt j))⟩) := by
  have arg := Fast.id src (fun j => Amount.state (n j) (x j) (ys j) (k j))
  have le j := Nat.le_of_lt (lt j)
  have mem := room.extend ((Foot.atom src k).pair (Foot.current list room ord.bound ok le))
  have req := (arg.fst.comp list).dnth mem arg.snd.fst lt
  have valid j := ok j _ (List.getElem_mem (lt j))
  have pay := arg.snd.snd.give req mem ord.bound valid
  have update := arg.snd.snd.payStep req mem (ord.comp arg.fst) valid
  have next := arg.snd.fst.succ ((list.dlen room).mono le)
  refine ⟨(arg.fst.pair (next.pair update)).congr ?_,req.fst.pair pay.run⟩
  intro j
  rw [Amount.state,Amount.next (lt j)]

theorem Fast.allocate (list : Fast src x (fun j => row (demand (n j)) (ys j)))
    (room : Space src x) (ord : Counter src x n) (ok : ∀ j, ∀ a ∈ ys j, a.id < n j) :
    Fast src x (fun j => row (weighted Data.atom) (Reassignment.choices (ys j))) := by
  let len j := (ys j).length
  let ix (m : Steps len) := m.1
  let state j k := Amount.state (n j) (x j) (ys j) k
  let answer j k := row (weighted Data.atom) (Amount.answer (ys j) k)
  have cap := list.dlen room
  have lt (m : Steps len) : m.2.val < (ys m.1).length := m.2.isLt
  have both := (list.pull ix).payAt (room.pull ix) (ord.pull ix) (fun m => ok m.1)
    (k := fun m : Steps len => m.2.val) lt
  have vs := ord.run.range ord.bound
  have zero := vs.map (vs.len room) fraction (fun _ _ => 0) (Fast.fixed _ _ _)
  have start : Fast src x (fun j => state j 0) :=
    (Fast.id _ _).pair ((Fast.const _ _ 0).pair ((Fast.fixed _ _ (fraction 1)).pair zero))
  refine list.dlength.recurse cap state answer start both.1 ?_ ?_
  · exact (Fast.nil _ _ (weighted Data.atom)).congr
      (by intro j;simp [answer,Amount.answer,Reassignment.allocate,Reassignment.weights])
  · have arg := Fast.id (fun m : Steps len => src m.1)
      (fun m => .pair (state m.1 m.2.val) (answer m.1 (m.2.val+1)))
    have size : Bound (fun m : Steps len => src m.1)
        (fun m => (Amount.answer (ys m.1) (m.2.val+1)).length) :=
      (cap.pull ix).mono (by intro m;rw [Amount.answerLength];exact Nat.sub_le _ _)
    exact ((arg.fst.comp both.2).cons arg.snd size).congr
      (by intro m;dsimp only [answer];rw [Amount.answerStep (lt m)])

end KMST.RAM
