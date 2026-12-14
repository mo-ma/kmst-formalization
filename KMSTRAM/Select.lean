import KMSTRAM.Cost

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

def cheaper (u v : Tree) := if v.cost < u.cost then v else u

theorem cheaper_assoc (x y z : Tree) : cheaper (cheaper x y) z = cheaper x (cheaper y z) := by
  unfold cheaper
  grind

theorem fold_cheaper (x : Tree) (xs : List Tree) :
    xs.foldl cheaper x = (choose x xs).1 := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [List.foldl_cons]
    have eq (l : List Tree) (y : Tree) :
        l.foldl cheaper (cheaper x y) = cheaper x (l.foldl cheaper y) := by
      induction l generalizing y with
      | nil => rfl
      | cons a l h =>
        rw [List.foldl_cons,List.foldl_cons,cheaper_assoc,h]
    rw [eq,ih,choose]
    dsimp only
    unfold cheaper
    split <;> split <;> grind

theorem fold_mem (x : Tree) (xs : List Tree) : xs.foldl cheaper x ∈ x :: xs := by
  rw [fold_cheaper]
  exact (choose_spec _ _).1

variable {ι : Type} {inst : ι → Instance} {x : ι → Data} {t : ι → Tree}
  {ts : ι → List Tree}

theorem Fast.cheapest
    (seed : Fast (fun i => (inst i).input) x (fun i => tree (t i)))
    (rest : Fast (fun i => (inst i).input) x (fun i => row tree (ts i)))
    (len : Bound (fun i => (inst i).input) (fun i => (ts i).length))
    (valid : ∀ i, ∀ u ∈ t i :: ts i, Feasible (inst i).G (inst i).k u) :
    Fast (fun i => (inst i).input) x (fun i => tree (KMST.choose (t i) (ts i)).1) := by
  let prev (j : Slots ts) := partialFold ts (fun _ => cheaper) t j.1 j.2.val
  let env (j : Slots ts) := Data.pair (x j.1) (.pair (tree (prev j)) (tree (item ts j)))
  let orig (j : Slots ts) := inst j.1
  have arg := Fast.id (fun j : Slots ts => (orig j).input) env
  have old := arg.snd.fst.cost (inst := orig) (by
    intro j
    apply valid j.1
    have mem := fold_mem (t j.1) ((ts j.1).take j.2.val)
    rcases List.mem_cons.mp mem with eq | tail
    · exact List.mem_cons.mpr (.inl eq)
    exact List.mem_cons_of_mem _ (List.take_subset _ _ tail))
  have new := arg.snd.snd.cost (inst := orig) (fun j =>
    valid j.1 _ (List.mem_cons_of_mem _ (item_mem ts j)))
  have test := (new.lt old).choose arg.snd.fst arg.snd.snd
  have step : Fast (fun j : Slots ts => (orig j).input) env
      (fun j => tree (cheaper (prev j) (item ts j))) := by
    refine test.congr ?_
    intro j
    unfold cheaper
    split <;> split <;> first | rfl | contradiction | omega
  have fold := rest.fold len tree (fun _ => cheaper) t seed step
  exact fold.congr (by intro i;rw [fold_cheaper])

end KMST.RAM
