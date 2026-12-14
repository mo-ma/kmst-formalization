import KMST.Purchase.Group

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Attach a short compulsory edge and record all previously seen
vertices. A site is credited only on its first hit, even when a shared
vertex occurs in several parts. -/
namespace KMST.Purchase
open Growth

structure Parcel where
  part : Part
  link : Edge
  prior : List Nat

def Parcel.nodes (p : Parcel) := p.part.nodes
def Parcel.edges (p : Parcel) := p.link :: p.part.edges

def Parcel.test (i : Input) (p : Parcel) : Test :=
  fun c => !(p.prior.any c.side) && discount i p.nodes c

def Parcel.quote (i : Input) (p : Parcel) : Piece :=
  ⟨p.part.cost,p.link.weight,mass (run i).trace (p.test i)⟩

def chooseLink (i : Input) (tol : Rat) (v : Nat) :=
  (i.G.edges.find? (fun e => decide (e.u = v ∧ e.v ∈ i.fixed ∧ e.weight ≤ tol))).getD
    (⟨v,v,0,Rat.le_refl⟩ : Edge)

def assign (i : Input) (tol : Rat) : List Nat → List Part → List Parcel
  | _, [] => []
  | seen, b::bs =>
    ⟨b,chooseLink i tol b.center,seen⟩ :: assign i tol (seen ++ b.nodes) bs

def packages (i : Input) (h tol : Rat) (t : Tree) := assign i tol [] (splitTree h t)

def quotes (i : Input) (ps : List Parcel) := ps.map (Parcel.quote i)

def sort (i : Input) (ps : List Parcel) :=
  ps.filter (fun p => (p.quote i).good) ++ ps.filter (fun p => !(p.quote i).good)

structure Linked (i : Input) (tol : Rat) (X : List Nat) (p : Parcel) : Prop where
  sound : Sound i.G X p.part
  input : p.link ∈ i.G.edges
  center : p.link.u = p.part.center
  fixed : p.link.v ∈ i.fixed
  short : p.link.weight ≤ tol

variable {i : Input} {t : Tree} {h tol : Rat} {v : Nat} {bs : List Part} {ps : List Parcel}

theorem link_spec (short : Short i tol) (hv : v < i.G.n) :
    let e := chooseLink i tol v
    e ∈ i.G.edges ∧ e.u = v ∧ e.v ∈ i.fixed ∧ e.weight ≤ tol := by
  unfold chooseLink
  cases eq : i.G.edges.find? (fun e => decide (e.u = v ∧ e.v ∈ i.fixed ∧ e.weight ≤ tol)) with
  | none =>
    obtain ⟨e,he,yes⟩ := short v hv
    exact False.elim (List.find?_eq_none.mp eq e he (decide_eq_true yes))
  | some e =>
    have yes := List.find?_some eq
    exact ⟨List.mem_of_find?_eq_some eq,of_decide_eq_true yes⟩

theorem assign_parts (i : Input) (tol : Rat) (seen : List Nat) (bs : List Part) :
    (assign i tol seen bs).map Parcel.part = bs := by
  induction bs generalizing seen with
  | nil => rfl
  | cons b bs ih => rw [assign,List.map_cons,ih]

theorem assign_linked (tree : Builds i.G t.vertices t.edges) (short : Short i tol)
    (sound : ∀ b ∈ bs, Sound i.G t.vertices b) (seen : List Nat) :
    ∀ p ∈ assign i tol seen bs, Linked i tol t.vertices p := by
  induction bs generalizing seen with
  | nil => simp [assign]
  | cons b bs ih =>
    obtain ⟨ok,rest⟩ := List.forall_mem_cons.mp sound
    rw [assign]
    obtain ⟨mem,center,fixed,le⟩ := link_spec short (tree.valid _ (ok.inside ok.center))
    exact List.forall_mem_cons.mpr ⟨⟨ok,mem,center,fixed,le⟩,ih rest _⟩

theorem packages_spec (tree : Builds i.G t.vertices t.edges) (short : Short i tol) (pos : 0 < h) :
    let ps := packages i h tol t
    (∀ p ∈ ps, Linked i tol t.vertices p) ∧
    (∀ w, w ∈ ps.flatMap Parcel.nodes ↔ w ∈ t.vertices) ∧
    Piece.Split (quotes i ps) t.cost h tol ∧ ps.length ≤ t.vertices.length := by
  intro ps
  obtain ⟨g,cover⟩ := split_spec tree pos
  have linked : ∀ p ∈ ps, Linked i tol t.vertices p := assign_linked tree short g.sound _
  have parts : ps.map Parcel.part = splitTree h t := assign_parts _ _ _ _
  have len := congrArg List.length parts
  rw [List.length_map] at len
  refine ⟨linked,?_,?_,by rw [len];exact g.length⟩
  · intro w
    rw [← cover,← parts,List.flatMap_map]
    rfl
  · constructor
    · have le := g.sum
      rw [← parts,total_map] at le
      rw [quotes,total_map]
      exact le
    · rw [quotes,List.length_map,len];exact g.count
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      exact g.small p.part (by rw [← parts];exact List.mem_map_of_mem hp)
    · intro x hx
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
      exact (linked p hp).short

theorem sort_perm (i : Input) (ps : List Parcel) : (sort i ps).Perm ps :=
  List.filter_append_perm _ _

theorem sort_quotes (i : Input) (ps : List Parcel) :
    quotes i (sort i ps) = Piece.order (quotes i ps) := by
  simp only [quotes,sort,Piece.order,List.map_append,List.filter_map,Function.comp_def]

theorem prefix_quotes (i : Input) {pre : List Parcel} (hp : pre <+: sort i ps) :
    quotes i pre <+: Piece.order (quotes i ps) := by
  rw [← sort_quotes]
  exact hp.map _

end KMST.Purchase
