import KMSTRAM.Filter
import KMSTRAM.RestoreValid

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Driver
set_option autoImplicit false

namespace Instance

abbrev Job := Slots keyList

def key : Job → Key := item keyList
def jobInput (j : Job) := Data.pair j.1.data (encodeKey fraction (key j))
def src (j : Job) := j.1.input

def restored (P : Instance → Plan) (j : Job) :=
  (P j.1).reconstruct j.1.G j.1.k (key j)

def Implements (P : Instance → Plan) :=
  Fast src jobInput (fun j => optional tree (restored P j))

theorem checked (P : Instance → Plan) (run : Implements P) :
    Fast input data (fun i => row tree
      (((P i).candidates i.G i.k i.keyList).filter (checkTree i.G i.k))) := by
  let ts (i : Instance) := (P i).candidates i.G i.k i.keyList
  have list : Fast input data (fun i => row tree (ts i)) :=
    key_generator.filterMap key_count tree (fun i => (P i).reconstruct i.G i.k) run
  have len : Bound input (fun i => (ts i).length) :=
    key_count.mono (fun _ => List.length_filterMap_le _ _)
  refine list.filter len (fun i => checkTree i.G i.k) ?_
  have arg := Fast.id (fun j : Slots ts => j.1.input)
    (fun j => .pair j.1.data (tree (item ts j)))
  have eq := Decides.eq arg.snd.fst.length
    (arg.fst.comp (quota.pull (fun j : Slots ts => j.1)))
  exact eq.congr (fun j => (candidate_check j.1 (P j.1) j.1.keyList (item_mem ts j)).symm)

theorem outer (P : Instance → Plan) (run : Implements P) :
    Fast input data (fun i => tree ((P i).answer i.G i.k i.keyList)) := by
  have len := key_count.mono (v := fun i => ((P i).candidates i.G i.k i.keyList).length)
    (fun _ => List.length_filterMap_le _ _)
  exact seed_fast.cheapest (inst := _root_.id) (checked P run)
    (len.mono (fun _ => List.length_filter_le _ _))
    (fun i => (P i).valid _ i.conn i.pos i.cap)

def actual (i : Instance) :=
  Second.plan Moving.solve (PrizeFlow.solve Test.metricTest) i.G i.k 0 (fun _ => 0)

theorem driver (run : Implements actual) : Realized := fromTree (outer actual run)

end Instance
end KMST.RAM
