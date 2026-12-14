import KMSTRAM.Exposure

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {a b : ι → Tree} {v : ι → Nat} {cs ds hs : ι → List Site} {c : ι → Site}
  {z vs : ι → List Nat} {g : ι → Closure.Gap} {gs : ι → List Closure.Gap}

open Closure

open Closure.Gap
variable {ls : ι → List Nat} {w r : ι → Nat} {tr : ι → Trial} {f : ι → Edge}

def trialData (t : Trial) := Data.pair (.atom t.y) (.pair (edge t.e) (.pair (.atom t.a) (.atom t.v)))

structure TrialOK (n : Nat) (p : Gap) (t : Trial) : Prop where
  aim : t.y < n
  edge : t.e ∈ p.F.edges
  ends : Ends t.e t.a t.v
  old : t.a < n
  new : t.v < n

theorem trial_ok {N : Nat} {p : Gap} {b : Trial} (h : GapOK N p) (mem : b ∈ p.trials) :
    TrialOK N p b := by
  obtain ⟨y,hy,mem⟩ := List.mem_flatMap.mp mem
  obtain ⟨e,he,mem⟩ := List.mem_flatMap.mp mem
  have ok := h.inside.ends _ he
  have aim := h.inside.valid _ hy
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact ⟨aim,he,.inl ⟨rfl,rfl⟩,ok.1,ok.2⟩
  · exact ⟨aim,he,.inr ⟨rfl,rfl⟩,ok.2,ok.1⟩

theorem Fill.leaf (h : Fill src x n g ls) (site : Fast src x (fun j => siteData (n j) (c j))) :
    Decides src x (fun j => (g j).Leaf (ls j) (c j)) := by
  have clear := site.avoids h.cap h.data.snd.snd.snd.fst h.space (fun j => (h.ok j).fixed)
  have num := site.boundary h.cap h.part (h.part.snd.len h.space)
    (fun j => (h.ok j).inside.shrink (mark (ls j)))
  exact clear.and (Decides.eq num (Fast.const _ _ 1))

theorem Fill.gate (h : Fill src x n g ls) (key : Fast src x (fun j => trialData (tr j)))
    (ok : ∀ j, TrialOK (n j) (g j) (tr j)) :
    Decides src x (fun j => Gate (g j).F (ls j) (tr j).y (tr j).e (tr j).a (tr j).v) := by
  have len := h.list.len h.space
  have old := Decides.mem key.snd.snd.fst h.list len
  have new := (Decides.mem key.snd.snd.snd h.list len).neg
  have left := h.data.fst.onShore key.snd.fst key.fst h.space
  have right := h.data.fst.onShore key.snd.fst key.snd.snd.snd h.space
  have same := (Decides.diff left right).neg
  refine (old.and (new.and same)).congr ?_
  exact fun j => ⟨fun ⟨u,v,w⟩ => ⟨(ok j).edge,(ok j).ends,u,v,Classical.byContradiction w⟩,
    fun z => ⟨z.old,z.fresh,fun a => a z.toward⟩⟩

theorem Fill.step (h : Fill src x n g ls) (key : Fast src x (fun j => trialData (tr j)))
    (ok : ∀ j, TrialOK (n j) (g j) (tr j)) :
    Decides src x (fun j => (g j).Step (ls j) (tr j).y (tr j).e (tr j).a (tr j).v) := by
  have goal := h.goal key.fst (fun j => (ok j).aim)
  let l j := (g j).D
  let ix (m : Slots l) := m.1
  have arg := Fast.id (fun m : Slots l => src m.1)
    (fun m => .pair (x m.1) (siteData (n m.1) (item l m)))
  have sub := h.slots h.data.snd.fst
  have hit := arg.snd.testSide sub.cap (arg.fst.comp (key.snd.snd.fst.pull ix)) (fun m => (ok m.1).old)
  have leaves := Decides.dall h.data.snd.fst h.space
    (fun j d => (g j).Leaf (ls j) d → d.side (tr j).a = true) ((sub.leaf arg.snd).imp hit)
  exact (goal.and ((h.gate key ok).and leaves)).congr
    (fun _ => ⟨fun ⟨a,b,c⟩ => ⟨a,b,c⟩,fun ⟨a,b,c⟩ => ⟨a,b,c⟩⟩)

end KMST.RAM
