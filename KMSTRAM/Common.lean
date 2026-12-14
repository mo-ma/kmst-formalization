import KMSTRAM.MoveBounds

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {a : ι → Tree} {v : ι → Nat} {cs : ι → List Site} {c : ι → Site}
  {z : ι → List Nat} {tr : ι → Trace}

open Closure

def payment (n : Nat) (p : Site × Rat) := Data.pair (siteData n p.1) (fraction p.2)

theorem Problem.trace (r : Problem src x i) :
    Fast src x (fun j => row (payment (i j).G.n) (run (i j)).trace) := by
  let l j := (RAM.ordinary (i j)).trace
  have list := r.ordinary.past.snd.fst
  have arg := Fast.id (fun m : Slots l => src m.1)
    (fun m => .pair (x m.1) (charge (i m.1).G.n (item l m)))
  have duration := arg.snd.snd.eval (.const _ _ 0) (list.dslots r.space)
  have val := list.dmap (list.dlen r.space) (fun j => payment (i j).G.n)
    (fun _ a => (a.1,a.2.eval 0)) (arg.snd.fst.pair duration.run)
  exact val.congr (by intro j;rw [← ordinary_eq];rfl)

theorem Fast.positive (l : Fast src x (fun j => row (payment (n j)) (tr j))) (s : Space src x) :
    Fast src x (fun j => row (siteData (n j)) (Bridge.positive (tr j))) := by
  have arg := Fast.id (fun m : Slots tr => src m.1)
    (fun m => .pair (x m.1) (payment (n m.1) (item tr m)))
  have pos := Decides.price (.const _ _ 0) (arg.snd.snd.price (l.dslots s))
  have rest := l.dfilter s (fun _ a => decide (0 < a.2)) (pos.congr (by simp))
  exact rest.dmap (rest.dlen s) (fun j => siteData (n j)) (fun _ => Prod.fst)
    (by exact (Fast.id _ _).snd.fst)

theorem Problem.active (r : Problem src x i) :
    Fast src x (fun j => row (siteData (i j).G.n) (Bridge.active (i j))) :=
  r.trace.positive r.space

theorem Fast.atomSite (key : Fast src x (fun j => .atom (v j))) (order : Counter src x n) :
    Fast src x (fun j => siteData (n j) (Bridge.atom (v j))) := by
  let vs j := List.range (n j)
  let ix (m : Slots vs) := m.1
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  refine key.pair ((order.run.range order.bound).filter (order.bound.mono (by simp))
    (fun j => (Bridge.atom (v j)).side) ?_)
  exact (Decides.eq arg.snd (arg.fst.comp (key.pull ix))).congr (by simp [ix,vs,Bridge.atom])

theorem Problem.core (r : Problem src x i) :
    Fast src x (fun j => row (siteData (i j).G.n) (Bridge.core (i j))) := by
  let vs j := (i j).vertices
  let ix (m : Slots vs) := m.1
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have atoms := r.vertices.dmap (r.vertices.len r.space) (fun j => siteData (i j).G.n)
    (fun _ => Bridge.atom) (arg.snd.atomSite ((r.orderRun.pull ix).comp arg.fst))
  have rest := atoms.dappend r.active r.space
  have head : Fast src x (fun j => siteData (i j).G.n whole) :=
    ((Fast.const _ _ 0).pair r.vertices).congr (by
      intro j;simp [siteData,side,whole,Input.vertices,List.filter_eq_self.mpr])
  exact Fast.dcons (a := fun _ => whole) (e := fun j => siteData (i j).G.n)
    head rest (rest.dlen r.space)

theorem Problem.ownerFunds (r : Problem src x i) (key : Fast src x (fun j => .atom (v j))) :
    Fraction src x (fun j => mass (run (i j)).trace (owner (i j) (v j))) := by
  have amt := Fast.ownedAmount r r.ordinary.past.snd.fst key
  refine (amt.eval (.const _ _ 0) r.space).congr ?_
  intro j
  rw [amount_eval,← ordinary_eq]
  rfl

end KMST.RAM
