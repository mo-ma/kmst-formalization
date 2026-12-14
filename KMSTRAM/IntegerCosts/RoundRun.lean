import KMSTRAM.IntegerCosts.Wire
import KMST.IntegerCosts.Transfer

namespace KMST.RAM.Short.Preprocess
open IntegerCosts Seed
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [knobs : Tuning]

variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {s : ι → Nat} {q : ι → Rat} {t : ι → Tree} {e : ι → Edge}

private theorem peak_as_min (t : Tree) :
    ((Test.least (fun b : Edge => -b.weight) t.edges).getD ⟨0,0,0,Rat.le_refl⟩).weight
      = peak t := by
  by_cases h : t.edges = []
  · simp [peak,h,Test.least]
  obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨y,eq,_⟩ := Test.has_least (fun b : Edge => -b.weight) ha
  obtain ⟨inside,best⟩ := Test.least_some eq
  rw [eq,Option.getD_some]
  refine Rat.le_antisymm ((peak_spec t).2 _ inside) (peak_le.mpr ⟨y.nonneg,?_⟩)
  intro b hb
  have le : -y.weight ≤ -b.weight := best b hb
  grind

theorem peakFast (h : Fast src x (fun i => tree (t i))) (storage : Space src x) :
    Fraction src x (fun i => peak (t i)) := by
  unfold tree at h
  let xs i := (t i).edges
  have r := h.snd.least storage (fun _ e => -e.weight) (by
    have arg := Fast.id (fun j : Slots xs => src j.1)
      (fun j => .pair (x j.1) (edge (item xs j)))
    exact (arg.snd.snd.snd.price (h.snd.slots storage)).neg.run)
  let zero : Edge := ⟨0,0,0,Rat.le_refl⟩
  have win := r.defaultVal (a := fun _ => zero) (Fast.fixed _ _ (edge zero))
  unfold edge at win
  exact (win.snd.snd.price storage).congr (fun _ => peak_as_min _)

theorem trialsFast : Fast wire datum (fun i => row tree (trials i.G i.k)) := by
  let rs (i : Instance) := List.range i.G.n
  have list := header.fst.range nBound
  refine list.map (list.len inputSpace) tree (fun i r => (fromRoot i.G i.k r).1) ?_
  let ix (j : Slots rs) := j.1
  have arg := Fast.id (fun j : Slots rs => wire j.1)
    (fun j => .pair (datum j.1) (.atom (item rs j)))
  exact growTree (arg.fst.comp (graph_data.pull ix)) (inst := ix)
    (arg.fst.comp (quota.pull ix)) arg.snd

theorem anchorFast : Fast wire datum (fun i => tree (anchor i.G i.k)) := by
  let ts (i : Instance) := trials i.G i.k
  have win := trialsFast.least inputSpace (fun _ => peak)
    (peakFast (t := item ts) (Fast.id _ _).snd (trialsFast.slots inputSpace)).run
  exact win.defaultVal (a := fun _ => ⟨[],[]⟩) (Fast.fixed _ _ (tree ⟨[],[]⟩))

theorem tauFast : Fraction wire datum (fun i => tau i.G i.k) :=
  peakFast anchorFast inputSpace

theorem sizeFast : Counter wire datum (fun i => i.k-1) :=
  (Counter.sub (a := Instance.k) ⟨quota,nBound.mono Instance.cap⟩ (.const _ _ 1))

theorem floorFast (f : Fraction src x q) :
    Fraction src x (fun i => (floorN (q i) : Rat)) := by
  have v := f.num.pos.div f.den (fun _ => Rat.den_pos _)
  exact Fraction.of_parts (Signed.nat v) (.const _ _ 1)
    (by intro i; simp [floorN]) (by intro i;simp)

theorem convertFast (a : Counter src x s) (b : Fraction src x q)
    (h : Fast src x (fun i => edge (e i))) (z : Space src x) :
    Fast src x (fun i => edge (convert (s i) (q i) (e i))) := by
  have lo := (Counter.const src x M).mul a
  have top := (Counter.const src x 2).mul (lo.mul a)
  have step := b.div (lo.run.cast lo.bound)
  unfold edge at h
  have v := floorFast ((h.snd.snd.price z).div step)
  have cap := top.run.cast top.bound
  have d := ((Decides.priceLE v cap).select fraction v.run cap.run).price z
  have price : Fraction src x (fun i => (label (s i) (q i) (e i) : Rat)) := by
    refine d.congr ?_
    intro i
    change (if ((floorN ((e i).weight / unit (s i) (q i))) : Rat) ≤ (limit (s i) : Rat)
      then ((floorN ((e i).weight / unit (s i) (q i))) : Rat) else (limit (s i) : Rat)) = _
    simp only [label,Nat.min_def,Rat.natCast_le_natCast]
    split <;> rfl
  exact h.fst.pair (h.snd.fst.pair price.run)

def pack (i : Instance) : Instance :=
  ⟨rounded i.G (i.k-1) (tau i.G i.k),i.k,connected _ _ i.conn,i.pos,i.cap⟩

theorem packFast : Fast wire datum (fun i => graph (pack i).G) := by
  have g := graph_data
  unfold graph at g
  refine g.fst.pair (g.snd.map edge_count edge
    (fun i => convert (i.k-1) (tau i.G i.k)) ?_)
  let es (i : Instance) := i.G.edges
  let ix (j : Slots es) := j.1
  have arg := Fast.id (fun j : Slots es => wire j.1)
    (fun j => .pair (datum j.1) (edge (item es j)))
  exact convertFast ((sizeFast.pull ix).comp arg.fst) ((tauFast.pull ix).comp arg.fst)
    arg.snd (g.snd.slots inputSpace)

end KMST.RAM.Short.Preprocess
