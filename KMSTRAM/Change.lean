import KMSTRAM.FeeSearch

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

theorem Problem.moving (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (done : Fast src x (fun j => row parcel (ps j)))
    (key : Fast src x (fun j => parcel (c j))) :
    Fast src x (fun j => tree (Moving.solve (i j) (ps j) (c j) (k j))) := by
  have seg : SegmentRun src x (fun j => ⟨i j,ps j,[c j]⟩) :=
    ⟨h,done,Fast.single (e := parcel) (a := c) key⟩
  exact seg.solve quota valid

theorem Problem.change (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (value : Fraction src x B)
    (b : Fast src x (fun j => tree (a j))) (ok : ∀ j, Builds (i j).G (a j).vertices (a j).edges) :
    Fast src x (fun j => tree (Second.change Moving.solve (i j) (B j) (a j) (k j))) := by
  let sorted j := Purchase.sort (i j) (Purchase.pieces (i j) (B j) (a j))
  let v j := Second.scan (i j) (k j) [] (sorted j)
  have list := h.sort valid (h.pieces value b ok) (fun j => pieces_ok (a := i j) (ok j) (B j))
  have found := h.scan valid quota list
  refine found.byOption (fun j o => tree (match o with
    | none => ⟨[],[]⟩
    | some (ps,p) => Purchase.restore (i j) (ps ++ [p]) (Moving.solve (i j) ps p (k j)) (k j)))
    (Fast.fixed _ _ (tree ⟨[],[]⟩)) ?_
  let ix (m : Present v) := m.val
  have arg := Fast.id (fun m : Present v => src m.val)
    (fun m => .pair (x m.val) (adjacency (payloadOf v m)))
  have sub := (h.pull ix).comp arg.fst (found.present h.space)
  have cap := (quota.pull ix).comp arg.fst
  have solve := sub.moving (fun m => valid m.val) cap arg.snd.fst arg.snd.snd
  exact sub.restore (arg.snd.fst.addParcel arg.snd.snd sub.space) solve cap

theorem Problem.direct (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (list : Fast src x (fun j => row parcel (Purchase.pieces (i j) (B j) (a j))))
    (value : Fraction src x B) (price : Fraction src x z) (choose : Decides src x (fun j => b j))
    (lo : Fraction src x t) (hi : Fraction src x q) :
    Fast src x (fun j => tree (Second.answer Moving.solve (i j) (k j) (B j) (a j) (z j)
      (.direct (b j) (t j) (q j)))) := by
  have p := h.line value
  have base := h.pick (h.enabled list) choose
  have link := (base.point p price).transition (base.point p lo) (base.point p hi)
    (fun _ => rfl) (fun _ => rfl) (fun j => picked_valid (c := Second.boughtGraph (i j) (B j) (a j)) (valid j) (valid j) _) quota
  have yes := (h.point p price).restore list link quota
  have no := link.orderTree h.data.snd.fst h.space
  exact (choose.select tree yes no).congr (by intro j;rfl)

theorem Problem.second (h : Problem src x i) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices)
    (quota : Counter src x k) (value : Fraction src x B)
    (b : Fast src x (fun j => tree (a j))) (ok : ∀ j, Builds (i j).G (a j).vertices (a j).edges) :
    Fast src x (fun j => tree (Second.second Moving.solve (i j) (k j) (B j) (a j))) := by
  have list := h.pieces value b ok
  have bought := h.enabled list
  have br := h.secondBracket bought valid valid value quota
  have z := h.secondBoundary bought value quota br
  have lo := br.fst.price h.space
  have hi := br.snd.price h.space
  have l := h.useFull value quota lo
  have r := h.useFull value quota hi
  have p := h.line value
  have left := ((h.pick bought l).point p z).size (fun j => picked_valid (c := Second.boughtGraph (i j) (B j) (a j)) (valid j) (valid j) _)
  have right := ((h.pick bought r).point p z).size (fun j => picked_valid (c := Second.boughtGraph (i j) (B j) (a j)) (valid j) (valid j) _)
  have one := h.direct valid quota list value z l lo z
  have two := h.direct valid quota list value z r z hi
  have three := (h.point p z).change valid quota value b ok
  have test := Decides.le quota.run left.run
  have other := Decides.lt right.run quota.run
  refine (test.branch one (other.branch two three)).congr ?_
  intro j
  dsimp only [Second.second,Second.action,Second.boughtGraph]
  split
  · rfl
  · split <;> rfl

end KMST.RAM
