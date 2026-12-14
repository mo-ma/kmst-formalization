import KMSTRAM.WindowRun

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

def insertByTime (ws : List History.Window) (v : Nat) : List Nat → List Nat
  | [] => [v]
  | u :: us =>
    if History.rank ws u ≤ History.rank ws v then v :: u :: us else u :: insertByTime ws v us

theorem insert_length (ws : List History.Window) (v : Nat) (us : List Nat) :
    (insertByTime ws v us).length = us.length + 1 := by
  induction us with
  | nil => rfl
  | cons u us ih => rw [insertByTime];split <;> simp [ih]

theorem insert_before (ws : List History.Window) (v : Nat) (l r : List Nat)
    (gt : ∀ u ∈ l, ¬ History.rank ws u ≤ History.rank ws v)
    (le : ∀ u ∈ r, History.rank ws u ≤ History.rank ws v) :
    insertByTime ws v (l ++ r) = l ++ v :: r := by
  induction l with
  | nil =>
    cases r with
    | nil => rfl
    | cons a r => exact if_pos (le _ List.mem_cons_self)
  | cons u l ih =>
    rw [List.cons_append,insertByTime,if_neg (gt _ List.mem_cons_self),
      ih (fun _ h => gt _ (List.mem_cons_of_mem _ h))]
    rfl

theorem sort_cons (ws : List History.Window) (v : Nat) (us : List Nat) :
    History.sort ws (v :: us) = insertByTime ws v (History.sort ws us) := by
  have tr : ∀ a b c, History.earlier ws a b = true → History.earlier ws b c = true →
      History.earlier ws a c = true := by simp [History.earlier];intros;omega
  have tot : ∀ a b, (History.earlier ws a b || History.earlier ws b a) = true := by
    simp [History.earlier];intros;omega
  obtain ⟨l,r,eq,sub,gt⟩ := List.mergeSort_cons tr tot v us
  have ok := (History.sort_spec ws (v :: us)).2
  unfold History.sort at *
  rw [eq] at ok
  rw [eq,sub]
  exact (insert_before ws v l r (by simpa [History.earlier] using gt)
    (List.pairwise_cons.mp (List.pairwise_append.mp ok).2.1).1).symm

theorem Fast.insertTime (windows : Fast src x (fun j => row pane (ws j))) (room : Space src x)
    (key : Fast src x (fun j => .atom (v j))) (list : Fast src x (fun j => row Data.atom (us j))) :
    Fast src x (fun j => row Data.atom (insertByTime (ws j) (v j) (us j))) := by
  let ix (m : Slots us) := m.1
  let tail (m : Slots us) := insertByTime (ws m.1) (v m.1) (after us m)
  have arg := Fast.id (fun m : Slots us => src m.1) (fun m => .pair (x m.1)
    (.pair (row Data.atom (item us m :: after us m)) (row Data.atom (tail m))))
  have sub := Fast.id (fun m : Slots us => src m.1) (fun m => .pair (x m.1) (.atom (item us m)))
  have left := (sub.fst.comp (windows.pull ix)).before (list.slots room) sub.snd
  have right := sub.fst.comp ((windows.before room key).pull ix)
  have hd := arg.snd.fst.uncons.fst
  have le := (Decides.le left.length right.length).comp (arg.fst.pair hd)
  have cap := ((list.len room).after.add (.const _ 1))
  have top := (arg.fst.comp (key.pull ix)).cons arg.snd.fst cap
  have rest := hd.cons arg.snd.snd (cap.mono (by intro m;simp [tail,insert_length]))
  refine list.suffix (list.len room) (fun j xs => row Data.atom (insertByTime (ws j) (v j) xs)) key.one ?_
  exact (le.select (row Data.atom) top rest).congr (by intro m;rfl)

theorem Fast.sortTime (windows : Fast src x (fun j => row pane (ws j))) (room : Space src x)
    (list : Fast src x (fun j => row Data.atom (us j))) :
    Fast src x (fun j => row Data.atom (History.sort (ws j) (us j))) := by
  let ix (m : Slots us) := m.1
  let tail (m : Slots us) := History.sort (ws m.1) (after us m)
  have arg := Fast.id (fun m : Slots us => src m.1) (fun m => .pair (x m.1)
    (.pair (row Data.atom (item us m :: after us m)) (row Data.atom (tail m))))
  have sub := Fast.id (fun m : Slots us => src m.1)
    (fun m => .pair (.pair (x m.1) (.atom (item us m))) (row Data.atom (tail m)))
  have len : Bound (fun m : Slots us => src m.1) (fun m => (tail m).length) :=
    (list.len room).after.mono (by simp [tail,History.sort])
  have mem := (list.slots room).extend (Foot.nats len)
  have run := (sub.fst.fst.comp (windows.pull ix)).insertTime mem sub.fst.snd sub.snd
  have data := (arg.fst.pair arg.snd.fst.uncons.fst).pair arg.snd.snd
  refine list.suffix (list.len room) (fun j xs => row Data.atom (History.sort (ws j) xs))
    ((Fast.nil _ _ Data.atom).congr (by simp [History.sort])) ?_
  exact (data.comp run).congr (by intro m;dsimp only;rw [sort_cons])

end KMST.RAM
