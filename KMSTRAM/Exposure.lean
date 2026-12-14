import KMSTRAM.FillTask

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

theorem Fast.avoids (site : Fast src x (fun j => siteData (n j) (c j)))
    (cap : Bound src n) (list : Fast src x (fun j => row Data.atom (ls j)))
    (s : Space src x) (valid : ∀ j, ∀ v ∈ ls j, v < n j) :
    Decides src x (fun j => Avoids (c j) (ls j)) :=
  (site.clearOf cap list (list.len s) valid).congr (by simp [Avoids])

theorem Fill.hits (h : Fill src x n g ls) (site : Fast src x (fun j => siteData (n j) (c j))) :
    Decides src x (fun j => Hits (c j) (ls j)) :=
  (site.clearOf h.cap h.list (h.list.len h.space) h.valid).neg.congr (by simp [Hits])

theorem Fill.exposed (h : Fill src x n g ls) (key : Fast src x (fun j => .atom (v j)))
    (ok : ∀ j, v j < n j) : Decides src x (fun j => (g j).Exposed (ls j) (v j)) := by
  have vs := h.data.fst.fst
  have old := Decides.mem key vs (vs.len h.space)
  have new := (Decides.mem key h.list (h.list.len h.space)).neg
  let l j := (g j).D
  let ix (m : Slots l) := m.1
  have arg := Fast.id (fun m : Slots l => src m.1)
    (fun m => .pair (x m.1) (siteData (n m.1) (item l m)))
  have sub := h.slots h.data.snd.fst
  have inside := arg.snd.testSide sub.cap (arg.fst.comp (key.pull ix)) (fun m => ok m.1)
  have clear := arg.snd.avoids sub.cap sub.list sub.space sub.valid
  have bad := Decides.dany h.data.snd.fst h.space
    (fun j d => d.side (v j) = true ∧ Avoids d (ls j)) (inside.and clear)
  exact (old.and (new.and bad.neg)).congr (fun _ => exposed_iff.symm)

theorem Fill.existsExposed (h : Fill src x n g ls) :
    Decides src x (fun j => ∃ w, (g j).Exposed (ls j) w) := by
  let vs j := (g j).F.vertices
  have arg := Fast.id (fun m : Slots vs => src m.1)
    (fun m => .pair (x m.1) (.atom (item vs m)))
  have sub := h.slots h.data.fst.fst
  have test := sub.exposed arg.snd (fun m => (h.ok m.1).inside.valid _ (item_mem vs m))
  refine (Decides.any h.data.fst.fst (h.data.fst.fst.len h.space)
    (fun j => (g j).Exposed (ls j)) test).congr ?_
  exact fun _ => ⟨fun ⟨_,_,he⟩ => ⟨_,he⟩,fun ⟨_,he⟩ => ⟨_,he.valid,he⟩⟩

theorem Fill.conflict (h : Fill src x n g ls) (site : Fast src x (fun j => siteData (n j) (c j))) :
    Decides src x (fun j => (g j).Conflict (ls j) (c j)) := by
  let vs j := (g j).F.vertices
  let ix (m : Slots vs) := m.1
  have arg := Fast.id (fun m : Slots vs => src m.1)
    (fun m => .pair (x m.1) (.atom (item vs m)))
  have sub := h.slots h.data.fst.fst
  have good (m : Slots vs) := (h.ok m.1).inside.valid _ (item_mem vs m)
  have test := sub.exposed arg.snd good
  have inside := (arg.fst.comp (site.pull ix)).testSide sub.cap arg.snd good
  have any := Decides.any h.data.fst.fst (h.data.fst.fst.len h.space)
    (fun j w => (g j).Exposed (ls j) w ∧ (c j).side w = true) (test.and inside)
  exact (h.hits site).and (any.congr (fun _ => Gap.bounded))

theorem Fill.goal (h : Fill src x n g ls) (key : Fast src x (fun j => .atom (v j)))
    (ok : ∀ j, v j < n j) : Decides src x (fun j => (g j).Goal (ls j) (v j)) := by
  have fallback := h.existsExposed.neg.and (Decides.eq key h.data.snd.snd.snd.snd)
  have aim := (h.exposed key ok).or fallback
  let l j := (g j).H
  let ix (m : Slots l) := m.1
  have arg := Fast.id (fun m : Slots l => src m.1)
    (fun m => .pair (x m.1) (siteData (n m.1) (item l m)))
  have sub := h.slots h.data.snd.snd.fst
  have inside := arg.snd.testSide sub.cap (arg.fst.comp (key.pull ix)) (fun m => ok m.1)
  have focus := Decides.dall h.data.snd.snd.fst h.space
    (fun j d => (g j).Conflict (ls j) d → d.side (v j) = true)
    ((sub.conflict arg.snd).imp inside)
  exact (aim.and focus).congr (fun _ => ⟨fun ⟨a,b⟩ => ⟨a,b⟩,fun ⟨a,b⟩ => ⟨a,b⟩⟩)

end KMST.RAM
