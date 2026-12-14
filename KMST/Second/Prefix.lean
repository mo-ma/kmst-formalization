import KMST.Second.Resolve

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! At the threshold it suffices to locate one adjacent pair of
prefixes that crosses the quota. The same scan works in either
direction. Only this single moving piece needs edge interpolation. -/
namespace KMST.Second
open Growth Purchase First

instance (k a b : Nat) : Decidable (Opposite k a b) := by unfold Opposite;infer_instance

def crossing (i : Input) (k : Nat) (ps : List Parcel) (p : Parcel) :=
  Opposite k (size (enabled i ps)) (size (enabled i (ps ++ [p])))

instance (i : Input) (k : Nat) (ps : List Parcel) (p : Parcel) :
    Decidable (crossing i k ps p) := by unfold crossing;infer_instance

def scan (i : Input) (k : Nat) : List Parcel → List Parcel → Option (List Parcel × Parcel)
  | _, [] => none
  | ps, p::tail =>
    if crossing i k ps p then some (ps,p)
    else scan i k (ps ++ [p]) tail

abbrev Solver := Input → List Parcel → Parcel → Nat → Tree

def change (solve : Solver) (i : Input) (B : Rat) (H : Tree) (k : Nat) : Tree :=
  match scan i k [] (sort i (pieces i B H)) with
  | none => ⟨[],[]⟩
  | some (ps,p) => Purchase.restore i (ps ++ [p]) (solve i ps p k) k

def Moves (solve : Solver) :=
  ∀ (i : Input) (B : Rat) (k : Nat) (ps : List Parcel) (p : Parcel),
    Connected i.G → i.fixed ⊆ i.vertices → Short i (rho explicit B) →
    crossing i k ps p →
    let t := solve i ps p k
    ∃ a : Rat, let j := network i ps [p] a
               Unordered j.G t ∧ i.fixed ⊆ t.vertices ∧ t.vertices.length = k ∧
                 SizeCost (First.value j k) (rho explicit B) t.cost

variable {i : Input} {k : Nat} {B mu : Rat} {O H : Tree} {solve : Solver}

theorem scan_spec {ps tail : List Parcel}
    (gap : Opposite k (size (enabled i ps)) (size (enabled i (ps ++ tail)))) :
    ∃ ds p, scan i k ps tail = some (ds,p) ∧ ds ++ [p] <+: ps ++ tail ∧ crossing i k ds p := by
  induction tail generalizing ps with
  | nil => simp [Opposite] at gap;omega
  | cons p tail ih =>
    rw [scan]
    by_cases hit : crossing i k ps p
    · rw [if_pos hit]
      exact ⟨ps,p,rfl,⟨tail,by simp⟩,hit⟩
    rw [if_neg hit]
    have rest : Opposite k (size (enabled i (ps ++ [p])))
        (size (enabled i ((ps ++ [p]) ++ tail))) := by
      rw [List.append_assoc,List.singleton_append]
      unfold crossing at hit
      unfold Opposite at *
      omega
    obtain ⟨ds,b,eq,pre,yes⟩ := ih rest
    rw [List.append_assoc,List.singleton_append] at pre
    exact ⟨_,_,eq,pre,yes⟩

def boughtGraph (i : Input) (B : Rat) (H : Tree) := enabled i (pieces i B H)

def Good (i : Input) (k : Nat) (C : Rat) (t : Tree) := Feasible i.G k t ∧ Witness C t.cost

theorem change_spec (solver : Moves solve) (h : Bought i k B mu O H)
    (order : mu ≤ i.price) (atT : First.value i k = threshold explicit B)
    (gap : Opposite k (size i) (size (boughtGraph i B H))) :
    Good i k O.cost (change solve i B H k) := by
  have off : size (enabled i []) = size i := by rw [size,off_pruned];rfl
  have both : Opposite k (size (enabled i [])) (size (enabled i ([] ++ sort i (pieces i B H)))) := by
    rw [off,List.nil_append,enabled_perm i (sort_perm _ _)]
    exact gap
  obtain ⟨ps,p,eq,pre,hit⟩ := scan_spec both
  rw [List.nil_append] at pre
  have links : ∀ x ∈ ps ++ [p], Linked i (rho explicit B) H.vertices x :=
    fun _ hx => h.linked _ ((sort_perm _ _).mem_iff.mp (pre.mem hx))
  obtain ⟨a,tree,keep,num,cost⟩ := solver i B k ps p h.ready.connected h.valid h.ready.short hit
  rw [change,eq]
  exact h.recover links (control _ _ _ _) tree (keep List.mem_cons_self)
    (Nat.le_of_eq num.symm) (h.switch order atT pre a) cost

end KMST.Second
