import KMSTRAM.PartStep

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

variable {G : ι → Graph} {T : ι → Table} {es : ι → List Edge} {e : ι → Edge}
  {v : ι → Nat} {l : ι → List Part} {d f : ι → Part}

def workTable (x : ι → Data) (i : ι → Input) (a : ι → Tree) (B : ι → Rat) (j : ι) (m : Nat) :=
  Data.pair (x j) (.pair (row edge ((a j).edges.drop m))
    (partsTable (i j).G.n (pending (B j) (a j).edges m)))

def remainingParts (b : Tree) (price : Rat) (m : Nat) :=
  group price (Purchase.root b.vertices) (b.edges.drop m) (pending price b.edges m)

theorem Problem.workTable (h : Problem src x i) (b : Fast src x (fun j => tree (a j)))
    (treeOK : ∀ j, Builds (i j).G (a j).vertices (a j).edges)
    (B : ι → Rat) (le : ∀ j, n j ≤ (a j).edges.length) :
    Space src (fun j => RAM.workTable x i a B j (n j)) := by
  have g := h.data.fst.bounds h.space h.order
  have len := b.snd.len h.space
  have table := Foot.table (T := fun j => pending (B j) (a j).edges (n j)) g len
    (fun j => (pending_ok (treeOK j) (B j) (n j) (le j)).bound)
  obtain ⟨d,cap,ok⟩ := b.snd.edgeRoom h.space
  have tail := Foot.edges (es := fun j => (a j).edges.drop (n j)) cap
    (len.mono (by simp)) (fun j e he => ok j e (List.mem_of_mem_drop he))
  exact h.space.extend (tail.pair table)

theorem Problem.splitTree (h : Problem src x i) (b : Fast src x (fun j => tree (a j)))
    (treeOK : ∀ j, Builds (i j).G (a j).vertices (a j).edges) (price : Fraction src x B) :
    Fast src x (fun j => row partData (Purchase.splitTree (B j) (a j))) := by
  let l j := (a j).edges
  let ix (m : Slots l) := m.1
  let env := RAM.workTable x i a B
  let tail j m := row partData (remainingParts (a j) (B j) m)
  have len := b.snd.len h.space
  have mem := (h.pull ix).workTable (b.pull ix) (fun m => treeOK m.1) (fun m => B m.1)
    (n := fun m => m.2.val) (fun m => Nat.le_of_lt m.2.isLt)
  have pos (m : Slots l) := pending_ok (treeOK m.1) (B m.1) m.2.val (Nat.le_of_lt m.2.isLt)
  have ends (m : Slots l) : (item l m).u < (i m.1).G.n ∧ (item l m).v < (i m.1).G.n := by
    have ok := pos m
    change Inventory _ _ ((l m.1).drop m.2.val) _ at ok
    rw [← at_slot l m] at ok
    exact ok.first.2
  have arg := Fast.id (fun m : Slots l => src m.1) (fun m => env m.1 m.2.val)
  have rest := arg.snd.fst.congr (z := fun m => row edge (item l m :: after l m))
    (fun m => congrArg (row edge) (at_slot l m).symm)
  have tick := arg.snd.snd.partStep mem rest.uncons.fst ((price.pull ix).comp arg.fst) ends
  have init : Fast src x (fun j => env j 0) := (Fast.id _ _).pair (b.snd.pair h.orderRun.unitTable)
  have run := b.snd.length.recurse len env tail init (by
    refine (arg.fst.pair (rest.uncons.snd.pair tick.1)).congr ?_
    intro m
    dsimp only [env,RAM.workTable]
    rw [pending_next _ _ m.2.isLt]
    rfl) (by
      have last := Fast.id src (fun j => env j (l j).length)
      have root := last.fst.comp (b.treeRoot h.space)
      have s := h.workTable b treeOK B (n := fun j => (l j).length) (fun _ => Nat.le_refl _)
      have final := last.snd.snd.getPart s root (fun j => root_ok (treeOK j))
      refine (Fast.single (e := partData) (a := fun j => pending (B j) (l j) (l j).length
        (Purchase.root (a j).vertices)) final).congr ?_
      intro j
      simp [tail,remainingParts,l,group]) (by
        have both := Fast.id (fun m : Slots l => src m.1)
          (fun m => .pair (env m.1 m.2.val) (tail m.1 (m.2.val+1)))
        have cap : Bound (fun m : Slots l => src m.1)
            (fun m => (remainingParts (a m.1) (B m.1) (m.2.val+1)).length) :=
          (len.after.add (.const _ 1)).mono (fun m => group_count _ _ _ _)
        have join := (both.fst.comp tick.2).append (tick.2.len mem) both.snd cap
        refine join.congr ?_
        intro m
        dsimp only [tail,remainingParts]
        conv => rhs;rw [← List.getElem_cons_drop m.2.isLt,group_step]
        rw [pending_next _ _ m.2.isLt]
        rfl)
  exact run

end KMST.RAM
