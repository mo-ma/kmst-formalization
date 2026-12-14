import KMSTRAM.IndexMap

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

theorem Problem.chooseLink (h : Problem src x i) (tol : Fraction src x t)
    (key : Fast src x (fun j => .atom (v j))) :
    Fast src x (fun j => edge (Purchase.chooseLink (i j) (t j) (v j))) := by
  let es j := (i j).G.edges
  let ix (m : Slots es) := m.1
  have list := h.data.fst.snd
  have arg := Fast.id (fun m : Slots es => src m.1)
    (fun m => .pair (x m.1) (edge (item es m)))
  have pick := list.find (list.len h.space) (fun j e =>
    decide (e.u = v j ∧ e.v ∈ (i j).fixed ∧ e.weight ≤ t j)) (by
      have same := Decides.eq arg.snd.fst (arg.fst.comp (key.pull ix))
      have fixed := Decides.mem arg.snd.snd.fst (arg.fst.comp (h.fixed.pull ix))
        ((h.fixed.len h.space).pull ix)
      have cheap := Decides.priceLE (arg.snd.snd.snd.price (list.slots h.space))
        ((tol.pull ix).comp arg.fst)
      exact (same.and (fixed.and cheap)).congr (by simp [ix,es]))
  exact pick.defaultVal (a := fun j => Edge.mk (v j) (v j) 0 Rat.le_refl)
    (key.pair (key.pair (Fast.fixed _ _ (fraction 0))))

theorem assign_eq (a : Input) (tol : Rat) (xs : List Nat) (bs : List Part) :
    assign a tol xs bs = bs.mapIdx (fun j b =>
      ⟨b,chooseLink a tol b.center,xs ++ (bs.take j).flatMap Part.nodes⟩) := by
  induction bs generalizing xs with
  | nil => rfl
  | cons b bs ih =>
    rw [assign,List.mapIdx_cons,ih]
    simp [List.append_assoc]

theorem Problem.assign (h : Problem src x i) (tol : Fraction src x t)
    (bs : Fast src x (fun j => row partData (l j))) :
    Fast src x (fun j => row parcel (Purchase.assign (i j) (t j) [] (l j))) := by
  let ix (m : Slots l) := m.1
  have arg := Fast.id (fun m : Slots l => src m.1) (indexed x partData l)
  have s := bs.indexedSpace h.space
  have sub := (h.pull ix).comp arg.fst.fst s
  have link := sub.chooseLink ((tol.pull ix).comp arg.fst.fst) arg.fst.snd.fst
  have len := bs.len h.space
  have before := (arg.fst.fst.comp (bs.pull ix)).take arg.snd (len.pull ix)
  have seen := before.dflatMap s (fun _ => Data.atom) (fun _ => Part.nodes)
    (by exact (Fast.id _ _).snd.snd.fst)
  have run := bs.mapIdx len parcel
    (fun j m b => ⟨b,Purchase.chooseLink (i j) (t j) b.center,((l j).take m).flatMap Part.nodes⟩)
    (arg.fst.snd.pair (link.pair seen))
  exact run.congr (by intro j;simp [assign_eq])

theorem Fraction.tolerance (a : Fraction src x B) :
    Fraction src x (fun j => rho explicit (B j)) :=
  (const _ _ explicit.eta).mul ((const _ _ explicit.eta).mul a)

theorem Problem.pieces (h : Problem src x i) (value : Fraction src x B)
    (b : Fast src x (fun j => tree (a j))) (ok : ∀ j, Builds (i j).G (a j).vertices (a j).edges) :
    Fast src x (fun j => row parcel (Purchase.pieces (i j) (B j) (a j))) :=
  h.assign value.tolerance (h.splitTree b ok ((Fraction.const _ _ explicit.eta).mul value))

def ParcelOK (N : Nat) (c : Parcel) :=
  (∀ v ∈ c.nodes, v < N) ∧ ∀ v ∈ c.prior, v < N

theorem assign_ok {N : Nat} (a : Input) (tol : Rat) {xs : List Nat} {bs : List Part}
    (prev : ∀ v ∈ xs, v < N) (parts : ∀ b ∈ bs, ∀ v ∈ b.nodes, v < N) :
    ∀ c ∈ assign a tol xs bs, ParcelOK N c := by
  induction bs generalizing xs with
  | nil => simp [assign]
  | cons b bs ih =>
    obtain ⟨ok,tail⟩ := List.forall_mem_cons.mp parts
    rw [assign]
    exact List.forall_mem_cons.mpr ⟨⟨ok,prev⟩,ih (List.forall_mem_append.mpr ⟨prev,ok⟩) tail⟩

theorem pieces_ok {a : Input} {b : Tree} (builds : Builds a.G b.vertices b.edges) (value : Rat) :
    ∀ c ∈ pieces a value b, ParcelOK a.G.n c :=
  assign_ok _ _ (by simp) (split_nodes builds _)

end KMST.RAM
