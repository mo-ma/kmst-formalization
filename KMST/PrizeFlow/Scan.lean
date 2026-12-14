import KMST.PrizeFlow.Cuts

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

/-! The newest edge is at the head. The recursive scan processes all
earlier edges before deciding whether to keep it. -/
namespace KMST.PrizeFlow
open Growth

def scan (i : Input) : List Edge → Cash × List Edge
  | [] => (start (fun _ => 0),[])
  | e :: es =>
    let (s,kept) := scan i es
    (merge i s (pair e) 0, if s.color e.u = s.color e.v then kept else e :: kept)

structure Scanned (i : Input) (es : List Edge) (s : Cash) (kept : List Edge) : Prop where
  reg : Regular i s
  all : Generates s es
  forest : Generates s kept
  sub : kept ⊆ es
  size : (labels i s).length + kept.length ≤ i.G.n

variable {i : Input} {es fs : List Edge} {x : Band} {s : Cash}

theorem scan_spec (valid : Within i es) :
    Scanned i es (scan i es).1 (scan i es).2 := by
  induction es with
  | nil =>
    refine ⟨regular_start rfl (fun _ _ => Rat.le_refl),Generates.initial _,
      Generates.initial _,List.Subset.refl _,?_⟩
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  | cons e es ih =>
    obtain ⟨he,tail⟩ := List.forall_mem_cons.mp valid
    have ok := ih tail
    simp only [scan]
    by_cases same : (scan i es).1.color e.u = (scan i es).1.color e.v
    · rw [if_pos same]
      refine ⟨ok.reg.merge he Rat.le_refl,ok.all.next ok.reg e 0,?_,fun _ h => List.mem_cons_of_mem _ (ok.sub h),
        Nat.le_trans (Nat.add_le_add_right (ok.reg.coarser _ _).length_le _) ok.size⟩
      intro f
      rw [ok.reg.const_merge,star_pair,← ok.forest]
      exact ⟨And.left,fun h => ⟨h,h _ _ same⟩⟩
    · rw [if_neg same]
      refine ⟨ok.reg.merge he Rat.le_refl,ok.all.next ok.reg e 0,ok.forest.next ok.reg _ _,List.cons_subset_cons _ ok.sub,?_⟩
      have diff : crossesSet (scan i es).1 (pair e) :=
        ⟨_,List.mem_cons_self,_,List.mem_cons_of_mem _ List.mem_cons_self,same⟩
      have := ok.reg.fewer he diff 0
      have := ok.size
      rw [List.length_cons];omega

theorem scan_ext (valid : Within i (fs ++ es)) :
    (scan i es).2 ⊆ (scan i (fs ++ es)).2 ∧
    Coarser (scan i es).1 (scan i (fs ++ es)).1 ∧
    ∀ e ∈ (scan i (fs ++ es)).2, (scan i es).1.color e.u = (scan i es).1.color e.v →
      e ∈ (scan i es).2 := by
  induction fs with
  | nil => exact ⟨List.Subset.refl _,.refl _,fun _ h _ => h⟩
  | cons a fs ih =>
    have tail : Within i (fs ++ es) := fun _ h => valid _ (List.mem_cons_of_mem _ h)
    obtain ⟨sub,coarse,out⟩ := ih tail
    simp only [List.cons_append,scan]
    refine ⟨?_,coarse.trans ((scan_spec tail).reg.to_merge _ _),?_⟩
    · split
      · exact sub
      · exact fun _ h => List.mem_cons_of_mem _ (sub h)
    · intro e he eq
      apply out _ _ eq
      split at he
      · exact he
      · rcases List.mem_cons.mp he with rfl|h
        · exact False.elim (by apply ‹_ ≠ _›;exact coarse _ _ eq)
        · exact h

end KMST.PrizeFlow
