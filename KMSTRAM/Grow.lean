import KMSTRAM.Greedy

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Seed
set_option autoImplicit false

def extend (t : Tree) (e : Edge) : Tree := ⟨e.v :: t.vertices,e :: t.edges⟩

def growOnce (G : Graph) (t : Tree) :=
  match (scan t.vertices G.oriented).1 with
  | none => t
  | some e => extend t e

theorem grow_succ (G : Graph) (k : Nat) (t : Tree) :
    (grow G (k+1) t).1 = growOnce G (grow G k t).1 := by
  induction k generalizing t with
  | zero =>
    rw [grow,grow]
    unfold growOnce
    cases (scan t.vertices G.oriented).1 <;> rfl
  | succ k ih =>
    rw [grow]
    cases h : (scan t.vertices G.oriented).1 with
    | none =>
      conv => rhs;rw [grow,h]
      change t = growOnce G t
      rw [growOnce,h]
    | some e =>
      conv => rhs;rw [grow,h]
      exact ih _

theorem grow_length (G : Graph) (k r : Nat) :
    let t := (grow G k ⟨[r],[]⟩).1
    t.vertices.length ≤ k+1 ∧ t.edges.length ≤ k := by
  induction k with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ k ih =>
    dsimp only at ih ⊢
    rw [grow_succ,growOnce]
    split <;> first | omega | (simp only [extend,List.length_cons];omega)

variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {inst : ι → Instance} {G : ι → Graph} {t : ι → Tree}

theorem Fast.oriented (h : Fast src x (fun i => graph (G i)))
    (len : Bound src (fun i => (G i).edges.length)) :
    Fast src x (fun i => row edge (G i).oriented) := by
  unfold graph at h
  let es (i : ι) := (G i).edges
  have flip := h.snd.map len edge (fun _ => Edge.flip) (by
    have env := Fast.id (fun j : Slots es => src j.1)
      (fun j => .pair (x j.1) (edge (item es j)))
    exact env.snd.snd.fst.pair (env.snd.fst.pair env.snd.snd.snd))
  exact h.snd.append len flip (len.mono (by simp))

theorem Fast.seedStep (g : Fast (fun i => (inst i).input) x (fun i => graph (inst i).G))
    (cur : Fast (fun i => (inst i).input) x (fun i => tree (t i)))
    (vs : Bound (fun i => (inst i).input) (fun i => (t i).vertices.length))
    (es : Bound (fun i => (inst i).input) (fun i => (t i).edges.length)) :
    Fast (fun i => (inst i).input) x (fun i => tree (growOnce (inst i).G (t i))) := by
  have sz := Instance.edge_count.pull inst
  have orient := g.oriented sz
  unfold tree at cur
  let val (i : ι) := (Seed.scan (t i).vertices (inst i).G.oriented).1
  have opt := cur.fst.scan orient vs ((sz.add sz).mono (by simp [Graph.oriented]))
    (fun i _ h => Bit.edge (inst i).k h)
  refine opt.isSome.casesOn ?_ ?_
  · let ix (j : {i // (val i).isSome}) := j.val
    have e := (opt.pull ix).get (fun j => j.property)
    let b (j : {i // (val i).isSome}) := (val j.val).get j.property
    have first := Fast.cons (a := fun j => (b j).v) e.snd.fst (cur.fst.pull ix) (vs.pull ix)
    have second := Fast.cons (a := b) e (cur.snd.pull ix) (es.pull ix)
    refine (first.pair second).congr ?_
    intro j
    have eq : (Seed.scan (t j.val).vertices (inst j.val).G.oriented).1 = Option.some (b j) :=
      (Option.some_get j.property).symm
    conv => rhs;rw [growOnce,eq]
    rfl
  · let ix (j : {i // ¬(val i).isSome}) := j.val
    refine (cur.pull ix).congr ?_
    intro j
    have eq : (Seed.scan (t j.val).vertices (inst j.val).G.oriented).1 = none :=
      Option.not_isSome_iff_eq_none.mp j.property
    rw [growOnce,eq]
    rfl

end KMST.RAM
