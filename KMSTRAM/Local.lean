import KMSTRAM.Restore
import KMSTRAM.Outer

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Metric Driver
set_option autoImplicit false

namespace Instance

theorem inputSpace : Space input data := Space.words input
theorem jobSpace : Space src jobInput := key_generator.slots inputSpace
theorem jobKey : Fast src jobInput (fun j => encodeKey fraction (key j)) :=
  (Fast.id src jobInput).snd

theorem jobGraph : Fast src jobInput (fun j => graph j.1.G) :=
  (Fast.id src jobInput).fst.comp (graph_data.pull (fun j : Job => j.1))

theorem jobSize : GraphSize src (fun j => j.1.G) := size.pull (fun j : Job => j.1)

theorem jobQuota : Fast src jobInput (fun j => .atom j.1.k) :=
  (Fast.id src jobInput).fst.comp (quota.pull (fun j : Job => j.1))

theorem jobBound : Bound src (fun j => j.1.k) :=
  (nBound.mono cap).pull (fun j : Job => j.1)

def region (j : Job) := regionOf j.1.G (key j)

theorem jobRegion : Fast src jobInput (fun j => row Data.atom (region j)) := by
  have price := jobKey.fst.price jobSpace
  have eta := Fraction.const src jobInput explicit.eta
  exact jobGraph.retained jobSize (eta.mul (eta.mul price)) jobKey.snd jobSpace

def attempt (P : Instance → Plan) (j : Job) := ((P j.1).eval (key j)).answer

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

theorem from_handler (h : Handles actual) : Realized := driver (reconstruct actual h)

end Instance
end KMST.RAM
