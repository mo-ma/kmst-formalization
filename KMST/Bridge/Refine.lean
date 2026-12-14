import KMST.Bridge.Support

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A common, computable set of pruning permissions. Keep every common
node whose vertices are optional, fully paid, and paid only inside it.
This contains a refinement of each side's inactive partition. -/
namespace KMST.Bridge
open Growth Closure Param Search

def Funded (i : Input) (d : Site) :=
  ∀ v ∈ i.vertices, d.side v = true →
    v ∉ i.fixed ∧ mass (run i).trace (owner i v) = i.price ∧
    ∀ c ∈ active i, c.owner = v → ∀ w ∈ i.vertices, c.side w = true → d.side w = true

instance (i : Input) (d : Site) : Decidable (Funded i d) := by
  unfold Funded;infer_instance

def refined (i : Input) := (core i).filter (fun c => decide (Funded i c))

variable {i : Input} {p : Form} {x z : Rat} {c d : Site} {v : Nat}

theorem active_core (i : Input) : active i ⊆ core i := by
  intro c hc
  exact List.mem_cons_of_mem _ (List.mem_append_right _ hc)

theorem refined_core (i : Input) : refined i ⊆ core i := List.filter_sublist.subset

theorem refined_paid (hc : c ∈ refined i) : Funded i c :=
  of_decide_eq_true (List.mem_filter.mp hc).2

theorem limiting_inside (lim : Limiting i p x z) (conn : Connected i.G)
    (mem : d ∈ inactive (point i p x)) (hv : v ∈ i.vertices) (yes : d.side v = true)
    (hc : c ∈ active (point i p z)) (own : c.owner = v) : Sub c.side d.side := by
  have live : c ∈ positive (limitTrace i p x z) :=
    transfer (run_spec (point i p z)).1.dual.positive
      (Flow.Equal.symm (limit_mass conn lim)) hc
  obtain ⟨t,ht,_⟩ := positive_iff.mp live
  exact (lim.exhausted mem _ hv yes).2.2 (c,t) ht own

theorem limiting_funded (lim : Limiting i p x z) (conn : Connected i.G)
    (mem : d ∈ inactive (point i p x)) : Funded (point i p z) d := by
  intro v hv hit
  exact ⟨(lim.exhausted mem _ hv hit).1,lim.paid conn mem v hv hit,
    fun _ hc own w _ => limiting_inside lim conn mem hv hit hc own w⟩

theorem largest {H : List Site} (lam : Laminar H) (P : Site → Prop)
    (overlap : ∀ c, P c → c.side v = true) (any : ∃ c ∈ H, P c) :
    ∃ c ∈ H, P c ∧ ∀ a ∈ H, P a → Sub a.side c.side := by
  induction H with
  | nil => simp at any
  | cons a H ih =>
    have sub : H ⊆ a::H := by simp
    by_cases tail : ∃ c ∈ H, P c
    · obtain ⟨c,hc,pc,max⟩ := ih (lam.sublist sub) tail
      by_cases pa : P a
      · rcases lam a List.mem_cons_self _ (sub hc) with ac|ca|dis
        · exact ⟨_,sub hc,pc,List.forall_mem_cons.mpr ⟨fun _ => ac,max⟩⟩
        · refine ⟨_,List.mem_cons_self,pa,List.forall_mem_cons.mpr ⟨fun _ => Sub.refl _,?_⟩⟩
          exact fun b hb pb => (max b hb pb).trans ca
        · exact False.elim (dis _ (overlap _ pa) (overlap _ pc))
      · exact ⟨_,sub hc,pc,List.forall_mem_cons.mpr ⟨fun h => False.elim (pa h),max⟩⟩
    · obtain ⟨c,hc,pc⟩ := any
      have eq := (List.mem_cons.mp hc).resolve_right (fun h => tail ⟨_,h,pc⟩)
      subst c
      exact ⟨_,List.mem_cons_self,pc,List.forall_mem_cons.mpr ⟨fun _ => Sub.refl _,
        fun b hb pb => False.elim (tail ⟨_,hb,pb⟩)⟩⟩

theorem refine_funded {j : Input} (lam : Laminar (core j)) (fund : Funded j d)
    (insideD : ∀ u ∈ j.vertices, d.side u = true → ∀ a ∈ active j, a.owner = u → Sub a.side d.side)
    (hv : v ∈ j.vertices) (yes : d.side v = true) :
    ∃ c ∈ refined j, c.side v = true ∧ Sub c.side d.side := by
  let P := fun c : Site => c.side v = true ∧ Sub c.side d.side
  have start : ∃ c ∈ core j, P c := by
    have atomV : atom v ∈ core j := List.mem_cons_of_mem _ (List.mem_append_left _
      (List.mem_map.mpr ⟨_,hv,rfl⟩))
    refine ⟨_,atomV,(atom v).own,?_⟩
    intro w hit
    have eq : w = v := eq_of_beq hit
    exact eq ▸ yes
  obtain ⟨c,hc,⟨hit,le⟩,max⟩ := largest (v := v) lam P (fun _ h => h.1) start
  have paid : Funded j c := by
    intro u hu cu
    obtain ⟨opt,full,_⟩ := fund u hu (le _ cu)
    refine ⟨opt,full,?_⟩
    intro a ha own w _ aw
    have common := active_core j ha
    have inside := insideD u hu (le _ cu) _ ha own
    have au : a.side u = true := by rw [← own];exact a.own
    rcases lam a common c hc with ac|ca|dis
    · exact ac _ aw
    · exact max a common ⟨ca _ hit,inside⟩ _ aw
    · exact False.elim (dis _ au cu)
  exact ⟨_,List.mem_filter.mpr ⟨hc,decide_eq_true paid⟩,hit,le⟩

theorem refine_member (lim : Limiting i p x z) (conn : Connected i.G)
    (mem : d ∈ inactive (point i p x)) (hv : v ∈ i.vertices) (yes : d.side v = true) :
    ∃ c ∈ refined (point i p z), c.side v = true ∧ Sub c.side d.side :=
  refine_funded ((common_family lim conn).1.sublist (by simp [family]))
    (limiting_funded lim conn mem) (fun _ hu yes _ ha => limiting_inside lim conn mem hu yes ha)
    hv yes

theorem core_count (i : Input) : (core i).length ≤ 1 + i.G.n + 2 * i.G.n ^ 2 := by
  have bound := (run_spec i).1.size
  have count := Nat.mul_le_mul_right i.G.n (run_spec i).2.2
  have filter : (active i).length ≤ (run i).trace.length := by
    rw [active,positive,List.length_map];exact List.length_filter_le _ _
  rw [core,List.length_cons,List.length_append,List.length_map,Input.vertices,List.length_range,
    Nat.pow_two,← Nat.mul_assoc]
  omega

end KMST.Bridge
