import KMSTRAM.MergeRun

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.RAM
open Growth PrizeFlow Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {s u₁ : ι → Cash} {d : ι → Rat} {us vs : ι → List Nat} {v : ι → Nat}
  {E : ι → PrizeFlow.Set} {a : ι → Budget} {b : ι → Band} {bs : ι → List Band}
  {r : ι → Row} {rs : ι → List (Support.Weight Row)} {f : ι → PrizeFlow.Frame}
  {o : ι → Offer} {es : ι → List Edge} {e : ι → Edge}
  {z : ι → Alarm} {pop : ι → Population} {st : ι → PrizeFlow.State Population}

theorem team_valid {j : Input} {a : Cash} : PrizeFlow.team j a ⊆ j.vertices :=
  List.cons_subset.mpr ⟨List.mem_range.mpr j.validRoot,fun _ hv => (List.mem_filter.mp hv).1⟩

theorem Problem.prizes (h : Problem src x i) :
    Fast src x (fun j => heights (i j).G.n (prize (i j))) := by
  have price := (h.each h.vertices).ownerFunds (Fast.id _ _).snd
  exact h.vertices.map (h.vertices.len h.space) fraction (fun j => prize (i j))
    ((Fraction.const _ _ prices.coeff).mul price).run

theorem Problem.initialCash (h : Problem src x i) :
    Bank src x i (fun j => PrizeFlow.start (prize (i j))) := by
  have ids : Fast src x (fun j => RAM.labels (i j).G.n id) := h.vertices.congr
    (by simp [RAM.labels,Input.vertices])
  exact ⟨h,ids.pair h.prizes⟩

namespace Bank
variable (h : Bank src x i s)
include h

theorem cell (key : Fast src x (fun j => .atom (v j))) (valid : ∀ j, v j ∈ (i j).vertices) :
    Fast src x (fun j => siteData (i j).G.n (PrizeFlow.cell (s j) (v j))) := by
  let vs j := (i j).vertices
  let ix (m : Slots vs) := m.1
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have left := (h.slots h.vertices).color arg.snd (item_mem _)
  have test := Decides.eq left (arg.fst.comp ((h.color key valid).pull ix))
  exact key.pair (h.vertices.dfilter h.space (fun j => (PrizeFlow.cell (s j) (v j)).side)
    (test.congr (by simp [PrizeFlow.cell,ix,vs])))

theorem group : Fast src x (fun j => row (siteData (i j).G.n) (PrizeFlow.group (i j) (s j))) :=
  h.team.dmap (h.team.len h.space) (fun j => siteData (i j).G.n) (fun j => PrizeFlow.cell (s j))
    ((h.slots h.team).cell (Fast.id _ _).snd (fun m => team_valid (item_mem _ m)))

theorem idle : Fast src x (fun j => row (siteData (i j).G.n) (PrizeFlow.idle (i j) (s j))) := by
  have c := (h.slots h.vertices).color (Fast.id _ _).snd (item_mem _)
  have sub := h.slots h.vertices
  have test := (Decides.mem c sub.team (sub.team.len sub.space)).neg
  have keys := h.vertices.dfilter h.space
    (fun j v => decide ((s j).color v ∉ PrizeFlow.team (i j) (s j))) (test.congr (by simp))
  exact keys.dmap (keys.len h.space) (fun j => siteData (i j).G.n) (fun j => PrizeFlow.cell (s j))
    ((h.slots keys).cell (Fast.id _ _).snd (fun m => (List.mem_filter.mp (item_mem _ m)).1))

theorem extend {tr : ι → Trace} (past : Fast src x (fun j => row (payment (i j).G.n) (tr j)))
    (time : Fast src x (fun j => fraction (d j))) :
    Fast src x (fun j => row (payment (i j).G.n)
      (Growth.extend (tr j) (PrizeFlow.group (i j) (s j)) (d j))) := by
  let ss j := PrizeFlow.group (i j) (s j)
  let ix (m : Slots ss) := m.1
  have arg := Fast.id (fun m : Slots ss => src m.1)
    (fun m => .pair (x m.1) (siteData (i m.1).G.n (item ss m)))
  have add := h.group.dmap (h.group.dlen h.space) (fun j => payment (i j).G.n)
    (fun j a => (a,d j)) (arg.snd.pair (arg.fst.comp (time.pull ix)))
  exact add.dappend past h.space

end Bank
end KMST.RAM
