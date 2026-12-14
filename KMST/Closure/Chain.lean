import KMST.Closure.Exchange

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A deterministic path of at most n-1 exchanges. The terminal order
of the edges may differ from that of the target. -/
namespace KMST.Closure
open Growth

structure Move where
  source : Tree
  drop : Edge
  add : Edge

def Move.dest (m : Move) := replaceEdge m.source m.drop m.add

def unwanted (R : Tree) (e : Edge) := decide (e ∉ R.edges)

def moves (R : Tree) (H : List Site) : Nat → Tree → List Move
  | 0, _ => []
  | n+1, F =>
    match F.edges.find? (unwanted R) with
    | none => []
    | some f =>
      let P := shore F f
      match R.edges.find? (admissible P H f) with
      | none => []
      | some e => ⟨F,f,e⟩ :: moves R H n (replaceEdge F f e)

inductive Chain (G : Graph) (R : Tree) (H : List Site) : Tree → List Move → Prop where
  | done {F : Tree} (same : F.edges.Perm R.edges) : Chain G R H F []
  | step {F : Tree} {f e : Edge} {ms : List Move}
      (ex : Exchange F (replaceEdge F f e) f e) (enters : e ∈ R.edges)
      (tree : Unordered G (replaceEdge F f e)) (fam : Family (replaceEdge F f e) H)
      (rest : Chain G R H (replaceEdge F f e) ms) :
      Chain G R H F (⟨F,f,e⟩ :: ms)

variable {G : Graph} {F R : Tree} {H : List Site} {n : Nat}

theorem moves_spec (first : Unordered G F) (last : Unordered G R)
    (same : F.vertices = R.vertices) (source : Family F H) (target : Family R H)
    (room : F.edges.countP (unwanted R) ≤ n) :
    Chain G R H F (moves R H n F) ∧ (moves R H n F).length ≤ n := by
  have done (F : Tree) (h : Unordered G F) (eq : F.vertices = R.vertices)
      (clean : ∀ e ∈ F.edges, ¬ unwanted R e = true) : Chain G R H F [] :=
    .done (sub_perm h last eq (fun e he => Classical.byContradiction
      (fun no => clean e he (decide_eq_true no))))
  induction n generalizing F with
  | zero =>
    exact ⟨done F first same (List.countP_eq_zero.mp (Nat.eq_zero_of_le_zero room)),Nat.le_refl _⟩
  | succ n ih =>
    simp only [moves]
    cases a : F.edges.find? (unwanted R) with
    | none => exact ⟨done F first same (List.find?_eq_none.mp a),Nat.zero_le _⟩
    | some f =>
      simp only
      have hf := List.mem_of_find?_eq_some a
      have bad := List.find?_some a
      cases b : R.edges.find? (admissible (shore F f) H f) with
      | none =>
        obtain ⟨e,he,yes⟩ := exchange_exists first last same target hf
        exact False.elim (List.find?_eq_none.mp b e he yes)
      | some e =>
        have he := List.mem_of_find?_eq_some b
        obtain ⟨diff,all⟩ := admissible_iff.mp (List.find?_some b)
        obtain ⟨hu,hv⟩ := last.ends e he
        rw [← same] at hu hv
        have tree := replace_tree first hf (last.input he) hu hv diff
        have ex := exchange_replace F hf e
        have fam : Family (replaceEdge F f e) H :=
          ⟨source.1,fun c hc => ex.joined (source.2 c hc) (all c hc)⟩
        have smaller : (replaceEdge F f e).edges.countP (unwanted R) ≤ n := by
          have ok : unwanted R e = false := by simp [unwanted,he]
          rw [(List.perm_cons_erase hf).countP_eq _,List.countP_cons,bad,if_pos rfl] at room
          simp only [replaceEdge,List.countP_cons,ok,Bool.false_eq_true,if_false]
          omega
        obtain ⟨tail,len⟩ := ih tree same fam smaller
        exact ⟨.step ex he tree fam tail,Nat.succ_le_succ len⟩

def transform (F R : Tree) (H : List Site) := moves R H F.edges.length F

theorem transform_spec (first : Unordered G F) (last : Unordered G R)
    (same : F.vertices = R.vertices) (source : Family F H) (target : Family R H) :
    Chain G R H F (transform F R H) ∧ (transform F R H).length + 1 ≤ F.vertices.length := by
  obtain ⟨ok,len⟩ := moves_spec first last same source target List.countP_le_length
  rw [← first.count]
  exact ⟨ok,Nat.succ_le_succ len⟩

end KMST.Closure
