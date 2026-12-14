import KMSTRAM.Charge

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param
set_option autoImplicit false

def isEdge : Resource → Bool
  | .edge _ => true
  | .payer _ => false

def resourceEdge : Resource → Edge
  | .edge e => e
  | .payer _ => ⟨0,0,0,Rat.le_refl⟩

def getPayer : Resource → Nat
  | .edge _ => 0
  | .payer v => v

theorem edge_case {a : Resource} (h : isEdge a) : a = .edge (resourceEdge a) := by
  cases a with
  | edge => rfl
  | payer => contradiction

theorem payer_case {a : Resource} (h : ¬isEdge a) : a = .payer (getPayer a) := by
  cases a with
  | edge => contradiction
  | payer => rfl

variable {ι : Type} {src : ι → List Nat} {x y : ι → Data} {a : ι → Resource}
  {i : ι → Input} {s : ι → Site} {p : ι → Search.Form}

abbrev Edges (a : ι → Resource) := {j // isEdge (a j)}
abbrev Payers (a : ι → Resource) := {j // ¬isEdge (a j)}

theorem Fast.byResource (h : Fast src x (fun j => resource (a j)))
    (l : Fast (fun j : Edges a => src j.val)
      (fun j => .pair (x j.val) (edge (resourceEdge (a j.val)))) (fun j => y j.val))
    (r : Fast (fun j : Payers a => src j.val)
      (fun j => .pair (x j.val) (.atom (getPayer (a j.val)))) (fun j => y j.val)) :
    Fast src x y := by
  let contents (a : Resource) := match a with
    | .edge e => edge e
    | .payer v => Data.atom v
  have flagRun := h.congr (z := fun j => .pair (flag (isEdge (a j))) (contents (a j)))
    (by intro j;dsimp only;cases a j <;> simp [flag,contents,resource,isEdge])
  have tag : Decides src x (fun j => isEdge (a j)) := flagRun.fst
  refine tag.casesOn ?_ ?_
  · have left := flagRun.snd.pull (fun j : Edges a => j.val)
    have val := left.congr (z := fun j => edge (resourceEdge (a j.val))) (by
      intro j
      dsimp only
      conv => lhs;rw [edge_case j.property])
    exact ((Fast.id _ _).pair val).comp l
  · have right := flagRun.snd.pull (fun j : Payers a => j.val)
    have val := right.congr (z := fun j => .atom (getPayer (a j.val))) (by
      intro j
      dsimp only
      conv => lhs;rw [payer_case j.property])
    exact ((Fast.id _ _).pair val).comp r

theorem Fast.meter (res : Fast src x (fun j => resource (a j)))
    (mem : ∀ j, a j ∈ (i j).resources)
    (site : Fast src x (fun j => siteData (i j).G.n (s j)))
    (order : Bound src (fun j => (i j).G.n))
    (root : Fast src x (fun j => .atom (i j).root)) :
    Decides src x (fun j => (a j).meter (i j) (s j)) := by
  unfold Decides
  refine res.byResource ?_ ?_
  · let ix (j : Edges a) := j.val
    let ed (j : Edges a) := resourceEdge (a j.val)
    have ends (j : Edges a) := by
      have h := mem j.val
      rw [edge_case j.property] at h
      exact (i j.val).G.endpoints (ed j) (by simpa [ed,Input.resources] using h)
    have env := Fast.id (fun j : Edges a => src j.val)
      (fun j => .pair (x j.val) (edge (ed j)))
    have cut := env.fst.comp (site.pull ix)
    have left := cut.testSide (order.pull ix) env.snd.fst (fun j => (ends j).1)
    have right := cut.testSide (order.pull ix) env.snd.snd.fst (fun j => (ends j).2)
    have xor := (left.and right.neg).or (left.neg.and right)
    refine Fast.congr xor ?_
    intro j
    dsimp only [ix]
    conv => rhs;rw [edge_case j.property]
    change _ = flag (Growth.crosses (ed j) (s j.val))
    unfold Growth.crosses
    cases (s j.val).side (ed j).u <;> cases (s j.val).side (ed j).v <;> simp
  · let ix (j : Payers a) := j.val
    have env := Fast.id (fun j : Payers a => src j.val)
      (fun j => .pair (x j.val) (.atom (getPayer (a j.val))))
    have cut := env.fst.comp (site.pull ix)
    have no := (cut.testSide (order.pull ix) (env.fst.comp (root.pull ix))
      (fun j => (i j.val).validRoot)).neg
    refine Fast.congr (no.and (Decides.eq cut.fst env.snd)) ?_
    intro j
    conv => rhs;dsimp only;rw [payer_case j.property]
    simp [ix,Resource.meter,owner,nonroot]

theorem Fast.resourceCap (res : Fast src x (fun j => resource (a j)))
    (price : Fast src x (fun j => form (p j))) :
    Fast src x (fun j => form (Param.cap (p j) (a j))) := by
  refine res.byResource ?_ ?_
  · have arg := Fast.id (fun j : Edges a => src j.val)
      (fun j => .pair (x j.val) (edge (resourceEdge (a j.val))))
    refine (arg.snd.snd.snd.pair (Fast.fixed _ _ (fraction 0))).congr ?_
    intro j
    conv => rhs;dsimp only;rw [edge_case j.property]
    rfl
  · have arg := Fast.id (fun j : Payers a => src j.val)
      (fun j => .pair (x j.val) (.atom (getPayer (a j.val))))
    refine (arg.fst.comp (price.pull (fun j : Payers a => j.val))).congr ?_
    intro j
    conv => rhs;dsimp only;rw [payer_case j.property]
    rfl

end KMST.RAM
