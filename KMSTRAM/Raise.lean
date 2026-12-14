import KMSTRAM.Halves

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {l : ι → List Rat} {fs : ι → List Form} {r : ι → Search.Result}

def highest (a : Rat) : List Rat → Rat
  | [] => a
  | b :: bs => if highest a bs < b then b else highest a bs

def lowerRoot (f : Form) := if 0 < f.slope then some f.root else none

theorem highest_mem (a : Rat) (bs : List Rat) : highest a bs ∈ a :: bs := by
  induction bs with
  | nil => simp [highest]
  | cons b bs ih =>
    rw [highest]
    split <;> simp_all <;> grind

theorem raise_eq (a : Rat) (gs : List Form) :
    (raiseTo a (gs.filterMap Form.cut)).1 = highest a (gs.filterMap lowerRoot) := by
  induction gs with
  | nil => rfl
  | cons f gs ih =>
    by_cases z : f.slope = 0
    · simp [Form.cut,lowerRoot,z,ih]
    by_cases pos : 0 < f.slope <;> simp [Form.cut,lowerRoot,z,pos,raiseTo,highest,ih]

theorem Fast.highest (list : Fast src x (fun j => row fraction (l j)))
    (a : Fraction src x t) (s : Space src x) :
    Fraction src x (fun j => RAM.highest (t j) (l j)) := by
  have len := list.len s
  have full := Fast.cons (a := t) a.run list len
  obtain ⟨d,cap,small⟩ := full.uniform s
  refine ⟨list.suffix len (fun j bs => fraction (RAM.highest (t j) bs)) a.run ?_,
    Precision.of_small cap (fun j => small j _ (highest_mem _ _))⟩
  let ix (m : Slots l) := m.1
  let env (m : Slots l) := Data.pair (x m.1)
    (.pair (row fraction (item l m :: after l m)) (fraction (RAM.highest (t m.1) (after l m))))
  have arg := Fast.id (fun m : Slots l => src m.1) env
  have h : Fraction _ env (item l) := ⟨arg.snd.fst.uncons.fst,
    Precision.of_small (cap.pull ix) (fun m => small _ _ (List.mem_cons_of_mem _ (item_mem l m)))⟩
  have r : Fraction _ env (fun m => RAM.highest (t m.1) (after l m)) :=
    ⟨arg.snd.snd,Precision.of_small (cap.pull ix) (by
      intro m
      apply small
      rcases List.mem_cons.mp (highest_mem (t m.1) (after l m)) with eq|mem
      · exact List.mem_cons.mpr (.inl eq)
      · exact List.mem_cons_of_mem _ (after_sub l m mem))⟩
  exact ((Decides.price r h).branch h.run r.run).congr
    (by intro m;dsimp only;rw [RAM.highest];split <;> rfl)

theorem Fast.intersect (b : Fast src x (fun j => bracket (r j)))
    (l : Fast src x (fun j => row form (fs j))) (s : Space src x) :
    Fraction src x (fun j => (Search.intersect (r j) (fs j)).1) := by
  have roots := l.filterMap (l.len s) fraction (fun _ => lowerRoot) (by
    have arg := Fast.id (fun m : Slots fs => src m.1) (fun m => .pair (x m.1) (form (item fs m)))
    have slope := arg.snd.snd.price (l.slots s)
    have val := (arg.snd.fst.price (l.slots s)).neg.div slope
    have good := Decides.price (.const _ _ 0) slope
    refine (good.branch ((Fast.const _ _ 1).pair val.run)
      (Fast.fixed _ _ (optional fraction none))).congr ?_
    intro m
    dsimp only [lowerRoot]
    split <;> rfl)
  exact (roots.highest (b.fst.price s) s).congr (by intro j;rw [Search.intersect,raise_eq])

end KMST.RAM
