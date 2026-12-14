import KMSTRAM.IntegerCosts.Wire

namespace KMST.RAM.Short.GridDriver
open Driver Metric
open Instance (encodeKey)
set_option autoImplicit false
set_option linter.unusedSectionVars false
variable [knobs : Tuning]

/-- A computable list of nonnegative cost estimates. -/
class CostGrid where
  values : Instance → List Rat
  nonnegative : ∀ i B, B ∈ values i → 0 ≤ B
  compute : Fast wire datum (fun i => row fraction (values i))

variable [gridSource : CostGrid]

def keyList (i : Instance) :=
  (gridSource.values i).flatMap fun B => (tuples i.G.n limit).map (Prod.mk B)
abbrev Job := Slots keyList
def key : Job → Key := item keyList
def restored (P : Instance → Plan) (j : Job) :=
  (P j.1).reconstruct j.1.G j.1.k (key j)
def region (j : Job) := regionOf j.1.G (key j)
def attempt (P : Instance → Plan) (j : Job) := ((P j.1).eval (key j)).answer
def localGraph (j : Job) := Metric.closure j.1.G (region j)
def root (j : Job) := (key j).2.headD 0
def localRoot (j : Job) := code (region j) (root j)
def required (j : Job) := (key j).2.tail.map (code (region j))
def Active (j : Job) := 0 < (key j).2.length ∧ localRoot j < (localGraph j).n
abbrev Valid := Subtype Active
def base (j : Valid) := First.base (localGraph j.val) (localRoot j.val)
  (required j.val) j.property.2
def price (j : Valid) := (key j.val).1
def goal (j : Valid) := j.val.1.k

theorem info (j : Job) : 0 ≤ (key j).1 ∧ ∀ v ∈ (key j).2, v < j.1.G.n := by
  have mem : key j ∈ keyList j.1 := item_mem keyList j
  obtain ⟨B,hb,hm⟩ := List.mem_flatMap.mp mem
  obtain ⟨A,ha,eq⟩ := List.mem_map.mp hm
  rw [← eq]
  exact ⟨gridSource.nonnegative _ _ hb,tuples_valid ha⟩

theorem includes (j : Job) : (key j).2 ⊆ region j := by
  intro v hv
  have good := (info j).2 _ hv
  have zero := (distances j.1.G j.1.conn).self v
  simp only [distances,good,and_self,if_true] at zero
  have eta : 0 ≤ explicit.eta := Rat.le_of_lt parameters_valid.etaLo
  refine retained_iff.mpr ⟨good,v,hv,?_⟩
  rw [zero]
  exact Rat.mul_nonneg eta (Rat.mul_nonneg eta (info j).1)

theorem fixed_valid (j : Valid) : (base j).fixed ⊆ (base j).vertices := by
  apply List.cons_subset.mpr
  refine ⟨List.mem_range.mpr (base j).validRoot,?_⟩
  intro u hu
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp (show u ∈ (key j.val).2.tail.map
    (code (region j.val)) from hu)
  exact List.mem_range.mpr (List.idxOf_lt_length_of_mem (includes j.val (List.mem_of_mem_tail hv)))

theorem guesses : Fast wire datum (fun i => row (row Data.atom) (tuples i.G.n limit)) :=
  header.fst.tuples nBound limit

theorem key_generator : Fast wire datum (fun i => row (encodeKey fraction) (keyList i)) := by
  let bs := gridSource.values
  let ts (j : Slots bs) := tuples j.1.G.n limit
  have grid := gridSource.compute
  have sz : Bound wire (fun i => (bs i).length) := grid.len inputSpace
  have cnt : Bound (fun j : Slots bs => wire j.1) (fun j => (ts j).length) :=
    (nBound.tuples limit).pull (fun j : Slots bs => j.1)
  refine grid.flatMap sz (encodeKey fraction) (fun i B => (tuples i.G.n limit).map (Prod.mk B))
    (cnt.mono (by simp [ts])) ?_
  let env (j : Slots bs) := Data.pair (datum j.1) (fraction (item bs j))
  have prev := (Fast.id (fun j : Slots bs => wire j.1) env).fst.comp
    (guesses.pull (fun j : Slots bs => j.1))
  refine prev.map cnt (encodeKey fraction) (fun j a => (item bs j,a)) ?_
  have arg := Fast.id (fun t : Slots ts => wire t.1.1)
    (fun t => .pair (env t.1) (row Data.atom (item ts t)))
  exact arg.fst.snd.pair arg.snd

theorem key_count : Bound wire (fun i => (keyList i).length) := key_generator.len inputSpace

def jobInput (j : Job) := Data.pair (datum j.1) (encodeKey fraction (key j))
def src (j : Job) := wire j.1

def Implements (P : Instance → Plan) :=
  Fast src jobInput (fun j => optional tree (restored P j))

theorem checked (P : Instance → Plan) (run : Implements P) :
    Fast wire datum (fun i => row tree
      (((P i).candidates i.G i.k (keyList i)).filter (checkTree i.G i.k))) := by
  let ts (i : Instance) := (P i).candidates i.G i.k (keyList i)
  have list : Fast wire datum (fun i => row tree (ts i)) :=
    key_generator.filterMap key_count tree (fun i => (P i).reconstruct i.G i.k) run
  have len : Bound wire (fun i => (ts i).length) :=
    key_count.mono (fun _ => List.length_filterMap_le _ _)
  refine list.filter len (fun i => checkTree i.G i.k) ?_
  have arg := Fast.id (fun j : Slots ts => wire j.1)
    (fun j => .pair (datum j.1) (tree (item ts j)))
  have eq := Decides.eq arg.snd.fst.length
    (arg.fst.comp (quota.pull (fun j : Slots ts => j.1)))
  exact eq.congr (fun j => (candidate_check j.1 (P j.1) (keyList j.1) (item_mem ts j)).symm)

theorem outer (P : Instance → Plan) (run : Implements P) :
    Fast wire datum (fun i => tree ((P i).answer i.G i.k (keyList i))) := by
  have len := key_count.mono (v := fun i => ((P i).candidates i.G i.k (keyList i)).length)
    (fun _ => List.length_filterMap_le _ _)
  exact cheapest seed_fast (inst := _root_.id) (checked P run)
    (len.mono (fun _ => List.length_filter_le _ _))
    (fun i => (P i).valid _ i.conn i.pos i.cap)

open Metric
theorem jobSpace : Space src jobInput := key_generator.slots inputSpace
theorem jobKey : Fast src jobInput (fun j => encodeKey fraction (key j)) :=
  (Fast.id src jobInput).snd

theorem jobGraph : Fast src jobInput (fun j => graph j.1.G) :=
  (Fast.id src jobInput).fst.comp (graph_data.pull (fun j : Job => j.1))

theorem jobSize : GraphSize src (fun j => j.1.G) := start.size.pull (fun j : Job => j.1)

theorem jobQuota : Fast src jobInput (fun j => .atom j.1.k) :=
  (Fast.id src jobInput).fst.comp (quota.pull (fun j : Job => j.1))

theorem jobBound : Bound src (fun j => j.1.k) :=
  (nBound.mono Instance.cap).pull (fun j : Job => j.1)

theorem jobRegion : Fast src jobInput (fun j => row Data.atom (region j)) := by
  have price := jobKey.fst.price jobSpace
  have eta := Fraction.const src jobInput explicit.eta
  exact jobGraph.retained jobSize (eta.mul (eta.mul price)) jobKey.snd jobSpace

def Handles (P : Instance → Plan) := Fast src jobInput (fun j => optional tree (attempt P j))

theorem reconstruct (P : Instance → Plan) (h : Handles P) : Implements P := by
  unfold Handles at h
  unfold Implements restored Plan.reconstruct
  refine h.optMap tree (fun j => Metric.restore j.1.G (region j) j.1.k) ?_
  let ix (l : Present (attempt P)) := l.val
  have arg := Fast.id (fun l : Present (attempt P) => src l.val)
    (fun l => .pair (jobInput l.val) (tree (payloadOf (attempt P) l)))
  exact (arg.fst.comp (jobGraph.pull ix)).restore (jobSize.pull ix)
    (arg.fst.comp (jobRegion.pull ix)) (arg.fst.comp (jobQuota.pull ix))
    (jobBound.pull ix) arg.snd (h.present jobSpace)

theorem local_graph : Fast src jobInput (fun j => graph (localGraph j)) :=
  jobGraph.closure jobSize jobRegion jobSpace

theorem local_size : GraphSize src localGraph :=
  local_graph.bounds jobSpace (jobRegion.len jobSpace)

theorem root_fast : Fast src jobInput (fun j => .atom (localRoot j)) :=
  jobRegion.idxOf (jobKey.snd.firstD (jobKey.snd.len jobSpace)) (jobRegion.len jobSpace)

theorem active_fast : Decides src jobInput Active :=
  (Decides.lt (Fast.const _ _ 0) jobKey.snd.length).and (Decides.lt root_fast local_graph.fst)

def raw (j : Valid) := src j.val
def env (j : Valid) := jobInput j.val
theorem storage : Space raw env := jobSpace.pull (fun j : Valid => j.val)
theorem start_graph : GraphSize raw (fun j => (base j).G) :=
  local_size.pull (fun j : Valid => j.val)

theorem problem_fast : Fast raw env (fun j => problem (base j)) := by
  let ix (j : Valid) := j.val
  have req := jobRegion.codes jobKey.snd.tail jobSpace
  exact (local_graph.pull ix).pair ((root_fast.pull ix).pair
    ((req.pull ix).pair (Fast.fixed _ _ (fraction 0))))

theorem price_fast : Fraction raw env price :=
  (jobKey.fst.price jobSpace).pull (fun j : Valid => j.val)

theorem goal_fast : Fast raw env (fun j => .atom (goal j)) :=
  jobQuota.pull (fun j : Valid => j.val)

theorem goal_bound : Bound raw goal := jobBound.pull (fun j : Valid => j.val)

theorem prepared : Problem raw env base := ⟨problem_fast,start_graph.vertices,storage⟩

theorem quota_run : Counter raw env goal := ⟨goal_fast,goal_bound⟩

end KMST.RAM.Short.GridDriver
