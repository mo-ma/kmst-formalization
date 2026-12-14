import KMSTRAM.Dependent

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param
set_option autoImplicit false

def labels (n : Nat) (c : Nat → Nat) := row Data.atom ((List.range n).map c)
def side (n : Nat) (s : Site) := (List.range n).filter s.side
def siteData (n : Nat) (s : Site) := Data.pair (.atom s.owner) (row Data.atom (side n s))
def charge (n : Nat) (a : Site × Search.Form) := Data.pair (siteData n a.1) (form a.2)
def interval (n : Nat) (a : Interval) :=
  Data.pair (labels n a.label) (.pair (row Data.atom a.leaders) (form a.duration))
def history (n : Nat) (h : Param.History) :=
  Data.pair (labels n h.color) (.pair (row (charge n) h.trace)
    (.pair (row edge h.recorded) (row (interval n) h.phases)))
def resource : Resource → Data
  | .payer v => .pair (.atom 0) (.atom v)
  | .edge e => .pair (.atom 1) (edge e)

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data} {n v : ι → Nat}
  {c : ι → Nat → Nat} {ss : ι → Site} {i : ι → Input}

theorem Fast.labelAt (l : Fast src x (fun j => labels (n j) (c j)))
    (cap : Bound src n) (key : Fast src x (fun j => .atom (v j))) (valid : ∀ j, v j < n j) :
    Fast src x (fun j => .atom (c j (v j))) := by
  unfold labels at l
  have run := l.nth key (cap.mono (by simp)) (by simpa using valid)
  exact run.congr (by intro j;simp)

theorem Fast.testSide (h : Fast src x (fun j => siteData (n j) (ss j)))
    (cap : Bound src n) (key : Fast src x (fun j => .atom (v j))) (valid : ∀ j, v j < n j) :
    Decides src x (fun j => (ss j).side (v j)) := by
  have len : Bound src (fun j => (side (n j) (ss j)).length) := by
    refine cap.mono ?_
    intro j
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  exact (Decides.mem key h.snd len).congr (by intro j;simp [side,valid j])

structure Problem (src : ι → List Nat) (x : ι → Data) (i : ι → Input) : Prop where
  data : Fast src x (fun j => problem (i j))
  order : Bound src (fun j => (i j).G.n)
  space : Space src x

namespace Problem

theorem pull (h : Problem src x i) (ix : κ → ι) :
    Problem (fun j => src (ix j)) (fun j => x (ix j)) (fun j => i (ix j)) :=
  ⟨h.data.pull ix,h.order.pull ix,h.space.pull ix⟩

theorem comp (h : Problem src x i) (arg : Fast src y x) (s : Space src y) : Problem src y i :=
  ⟨arg.comp h.data,h.order,s⟩

theorem vertices (h : Problem src x i) :
    Fast src x (fun j => row Data.atom (i j).vertices) := h.data.fst.fst.range h.order

theorem fixed (h : Problem src x i) :
    Fast src x (fun j => row Data.atom (i j).fixed) :=
  Fast.cons (a := fun j => (i j).root) h.data.snd.fst h.data.snd.snd.fst (h.data.snd.snd.fst.len h.space)

theorem price (h : Problem src x i) :
    Fraction src x (fun j => (i j).price) := h.data.snd.snd.snd.price h.space

theorem priority (h : Problem src x i) :
    Fast src x (fun j => row Data.atom (Growth.priority (i j))) := by
  let vs j := (i j).vertices
  have list := h.vertices
  have len := list.len h.space
  have sub := list.filter len (fun j v => decide (v ∈ (i j).fixed)) (by
    let ix (l : Slots vs) := l.1
    have arg := Fast.id (fun l : Slots vs => src l.1)
      (fun l => .pair (x l.1) (.atom (item vs l)))
    exact (Decides.mem arg.snd (arg.fst.comp (h.fixed.pull ix))
      ((h.fixed.len h.space).pull ix)).congr (by simp [ix,vs]))
  have tail := sub.append (sub.len h.space) list len
  exact Fast.cons (a := fun j => (i j).root) h.data.snd.fst tail (tail.len h.space)

theorem resources (h : Problem src x i) :
    Fast src x (fun j => row resource (i j).resources) := by
  have list := h.data.fst.snd
  have first := list.map (list.len h.space) resource (fun _ => Resource.edge)
    (by exact (Fast.const _ _ 1).pair (Fast.id _ _).snd)
  have second := h.vertices.map (h.vertices.len h.space) resource (fun _ => Resource.payer)
    (by exact (Fast.const _ _ 0).pair (Fast.id _ _).snd)
  exact first.append (first.len h.space) second (second.len h.space)

end Problem
end KMST.RAM
