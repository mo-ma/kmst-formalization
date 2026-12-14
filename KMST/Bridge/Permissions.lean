import KMST.Bridge.Route

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Change from the original pruning family to the common one while
maintaining a covering family at every intermediate step. -/
namespace KMST.Bridge
open Growth Closure Param Search

def removeOne (F : Tree) (H : List Site) (Z : List Nat) (c : Site) (D : List Site) : List Gap :=
  match (close F D Z).vertices.find? c.side with
  | none => []
  | some z => [⟨F,c::D,H,Z,z⟩]

def removeList (F : Tree) (H : List Site) (Z : List Nat) (D : List Site) :
    List Site → List Gap
  | [] => []
  | c::cs => removeOne F H Z c (cs ++ D) ++ removeList F H Z D cs

variable {i j : Input} {F : Tree} {H C D : List Site} {c : Site} {p : Form} {x z : Rat}

theorem Base.remove (h : Base i F H) (both : Permitted i H (c::D)) :
    Route i (size F (c::D) i.fixed) (size F D i.fixed) (removeOne F H i.fixed c D) := by
  have ne : i.fixed ≠ [] := by simp [Input.fixed]
  have eq := permission h.tree (h.perms both) h.keep ne
  unfold removeOne
  unfold requireHit at eq
  cases hit : (close F D i.fixed).vertices.find? c.side with
  | none =>
    rw [hit] at eq
    exact route_eq (congrArg (fun t => t.vertices.length) eq)
  | some w =>
    rw [hit] at eq
    have hw := (spec h.tree h.keep ne D).vertices.subset (List.mem_of_find?_eq_some hit)
    exact (h.first both hw).end_eq (congrArg (fun t => t.vertices.length) eq)

theorem Base.changes (h : Base i F H)
    (stages : ∀ A : List Site, A ⊆ C → Permitted i H (A ++ D)) :
    Route i (size F (C ++ D) i.fixed) (size F D i.fixed) (removeList F H i.fixed D C) := by
  induction C with
  | nil => exact route_eq rfl
  | cons c cs ih =>
    have sub : cs ⊆ c::cs := by simp
    have first := h.remove (c := c) (D := cs ++ D)
      (stages _ (List.Subset.refl _))
    exact first.append (ih (fun A ha => stages A (List.Subset.trans ha sub)))

theorem remove_length (F : Tree) (H : List Site) (Z : List Nat) (D C : List Site) :
    (removeList F H Z D C).length ≤ C.length := by
  induction C with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    rw [removeList,List.length_append,List.length_cons]
    unfold removeOne
    split <;> simp <;> omega

def side (i j : Input) :=
  removeList (raw j) (family i j) i.fixed (inactive j) (refined i) ++
    removeList (raw j) (family i j) i.fixed (refined i) (inactive j)

theorem sampleBase (lim : Limiting i p x z) (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices) :
    Base (point i p z) (raw (point i p x)) (family (point i p z) (point i p x)) :=
  ⟨raw_tree (i := point i p x) conn,rfl,valid,fun _ he => lim.tight conn he,
    common_family lim conn,List.mem_append_left _ List.mem_cons_self,
    fun _ h => List.mem_append_left _ (active_core _ h)⟩

theorem commonPerm (lim : Limiting i p x z) (conn : Connected i.G) :
    Permitted (point i p z) (core (point i p z)) (refined (point i p z)) :=
  ⟨refined_core _,fun _ h => refined_paid h,_,_,
    layers lim conn (Or.inr (List.Subset.refl _)),limit_mass conn lim⟩

theorem side_spec (lim : Limiting i p x z) (conn : Connected i.G) (valid : i.fixed ⊆ i.vertices) :
    let j := point i p x
    let u := point i p z
    Route u (pruned j).vertices.length (size (raw j) (refined u) u.fixed) (side u j) := by
  intro j u
  have base := sampleBase lim conn valid
  have old : inactive j ⊆ family u j := by simp [family]
  have new : refined u ⊆ family u j := fun _ h => List.mem_append_left _ (refined_core u h)
  have orig (A : List Site) (ha : A ⊆ refined u) : Permitted u (family u j) (A ++ inactive j) := by
    refine ⟨List.append_subset.mpr ⟨List.Subset.trans ha new,old⟩,?_,_,_,
      layers lim conn (Or.inl (by simp [j])),limit_mass conn lim⟩
    intro d hd
    rcases List.mem_append.mp hd with mem|mem
    · exact refined_paid (ha mem)
    · exact limiting_funded lim conn mem
  have shared (A : List Site) (ha : A ⊆ inactive j) : Permitted u (family u j) (A ++ refined u) := by
    refine ⟨List.append_subset.mpr ⟨List.Subset.trans ha old,new⟩,?_,_,_,
      layers lim conn (Or.inr (by simp [u])),limit_mass conn lim⟩
    intro d hd
    rcases List.mem_append.mp hd with mem|mem
    · exact limiting_funded lim conn (ha mem)
    · exact refined_paid mem
  have left := (base.changes orig).symm
  have right := base.changes shared
  have eq : close (raw j) (refined u ++ inactive j) u.fixed =
      close (raw j) (inactive j ++ refined u) u.fixed :=
    order_independent base.tree (base.perms (orig _ (List.Subset.refl _))) base.keep
      (by simp [Input.fixed]) (fun d => by simp [or_comm])
  rw [← sampled j]
  exact (left.end_eq (congrArg (fun t => t.vertices.length) eq)).append right

end KMST.Bridge
