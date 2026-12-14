import KMSTRAM.Extract

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Metric
set_option autoImplicit false

structure GraphSize {ι : Type} (src : ι → List Nat) (G : ι → Graph) : Prop where
  vertices : Bound src (fun i => (G i).n)
  edges : Bound src (fun i => (G i).edges.length)
  prices : ∃ d, Bound src d ∧ ∀ i, ∀ e ∈ (G i).oriented, Bit.Small (d i) e.weight

theorem Instance.size : GraphSize Instance.input Instance.G :=
  ⟨Instance.nBound,Instance.edge_count,_,Bound.input _,fun i _ he => Bit.edge i.k he⟩

variable {ι κ : Type} {src : ι → List Nat} {x : ι → Data}
  {G : ι → Graph} {ps : ι → List Path} {n : ι → Nat}

theorem GraphSize.pull (h : GraphSize src G) (ix : κ → ι) :
    GraphSize (fun j => src (ix j)) (fun j => G (ix j)) := by
  obtain ⟨d,cap,w⟩ := h.prices
  exact ⟨h.vertices.pull ix,h.edges.pull ix,_,cap.pull ix,fun j => w (ix j)⟩

theorem GraphSize.oriented (h : GraphSize src G) :
    Bound src (fun i => (G i).oriented.length) :=
  (h.edges.add h.edges).mono (by simp [Graph.oriented])

theorem GraphSize.sum {p : ι → Path} (h : GraphSize src G)
    (inc : ∀ i, p i ⊆ (G i).oriented) (len : Bound src (fun i => (p i).length))
    (run : Fast src x (fun i => row edge (p i))) :
    Fraction src x (fun i => value (p i)) := by
  obtain ⟨_,bound,w⟩ := h.prices
  exact run.totalCost len bound (fun i e he => w _ _ (inc i he))

abbrev pathData := row edge
abbrev optionPath := optional pathData
abbrev tableData := row optionPath

theorem Fast.bestPath (h : Fast src x (fun i => row pathData (ps i)))
    (len : Bound src (fun i => (ps i).length))
    (g : GraphSize src G) (cap : Bound src n)
    (valid : ∀ i, ∀ p ∈ ps i, p ⊆ (G i).oriented ∧ p.length ≤ n i) :
    Fast src x (fun i => optionPath (best (ps i))) := by
  refine h.suffix len (fun _ l => optionPath (best l)) (Fast.fixed _ _ (optionPath none)) ?_
  let ix (j : Slots ps) := j.1
  let v (j : Slots ps) := best (after ps j)
  let env (j : Slots ps) := Data.pair (x j.1)
    (.pair (row pathData (item ps j :: after ps j)) (optionPath (v j)))
  have arg := Fast.id (fun j : Slots ps => src j.1) env
  have cur := arg.snd.fst.uncons.fst
  have tail := arg.snd.snd
  have ok (j : Slots ps) := valid _ _ (item_mem ps j)
  have now := (g.pull ix).sum (p := item ps) (fun j => (ok j).1)
    ((cap.pull ix).mono (fun j => (ok j).2)) cur
  refine tail.isSome.casesOn ?_ ?_
  · let J := {j // (v j).isSome}
    let f (l : J) := l.val
    let path (l : J) := (v l.val).get l.property
    have eq (l : J) : best (after ps l.val) = Option.some (path l) :=
      (Option.some_get l.property).symm
    have good (l : J) : path l ⊆ (G l.val.1).oriented ∧ (path l).length ≤ n l.val.1 := by
      have spec := best_spec (after ps l.val)
      rw [eq l] at spec
      exact valid _ _ (after_sub ps l.val spec.1)
    have prev := (tail.pull f).get (fun l => l.property)
    have prior := ((g.pull ix).pull f).sum (p := path) (fun l => (good l).1)
      (((cap.pull ix).pull f).mono (fun l => (good l).2)) prev
    have test := Decides.priceLE (now.pull f) prior
    refine (test.branch ((cur.pull f).some (e := pathData) (a' := fun l => item ps (f l)))
      (prev.some (e := pathData) (a' := path))).congr ?_
    intro l
    conv => rhs;dsimp only;rw [best,eq l]
    dsimp only [f]
    split <;> rfl
  let f (l : {j // ¬ (v j).isSome}) := l.val
  refine ((cur.pull f).some (e := pathData) (a' := fun l => item ps (f l))).congr ?_
  intro l
  have eq : best (after ps l.val) = none := Option.not_isSome_iff_eq_none.mp l.property
  dsimp only
  rw [best,eq]

end KMST.RAM
