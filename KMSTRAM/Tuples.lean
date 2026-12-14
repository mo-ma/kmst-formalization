import KMSTRAM.Range
import KMSTRAM.Bridge

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Driver
set_option autoImplicit false

namespace Instance

theorem original : Fast input data (fun i => row Data.atom i.input) :=
  (Fast.id input data).congr (fun i => (row_words i.input).symm)

theorem header : Fast input data (fun i => .pair (.atom i.G.n)
    (row Data.atom (i.k :: i.G.edges.length :: i.G.edges.flatMap Edge.encode))) := by
  have h := original
  unfold input Graph.encode at h
  exact h.uncons

theorem nBound : Bound input (fun i => i.G.n) :=
  (Bound.input input).mono (fun i => vertices_le_bits i.conn i.k)

theorem quota : Fast input data (fun i => .atom i.k) :=
  header.snd.uncons.fst

theorem edges : Fast input data
    (fun i => .pair (.atom i.G.edges.length) (row Data.atom (i.G.edges.flatMap Edge.encode))) :=
  header.snd.uncons.snd.uncons

theorem guesses : Fast input data (fun i => row (row Data.atom) (tuples i.G.n limit)) :=
  header.fst.tuples nBound limit

def encodeKey (price : Rat → Data) (k : Key) := Data.pair (price k.1) (row Data.atom k.2)

theorem keys_of_grid (price : Rat → Data)
    (grid : Fast input data (fun i => row price (Grid.grid explicit resolution (bits i.input)))) :
    Fast input data (fun i => row (encodeKey price) (keys i.G.n (bits i.input) limit)) := by
  let bs (i : Instance) := Grid.grid explicit resolution (bits i.input)
  let ts (j : Slots bs) := tuples j.1.G.n limit
  have sz : Bound input (fun i => (bs i).length) := by
    refine (((Bound.const _ 3).mul ((Bound.const _ resolution).mul
      (Bound.input input))).add (Bound.const _ 1)).mono ?_
    intro i
    rw [show (bs i).length = _ from Grid.count explicit resolution (bits i.input)]
    exact Nat.le_refl _
  have cnt : Bound (fun j : Slots bs => j.1.input) (fun j => (ts j).length) :=
    (nBound.tuples limit).pull (fun j : Slots bs => j.1)
  refine grid.flatMap sz (encodeKey price) (fun i B => (tuples i.G.n limit).map (Prod.mk B))
    (cnt.mono (by simp [ts])) ?_
  let env (j : Slots bs) := Data.pair j.1.data (price (item bs j))
  have prev := (Fast.id (fun j : Slots bs => j.1.input) env).fst.comp
    (guesses.pull (fun j : Slots bs => j.1))
  refine prev.map cnt (encodeKey price) (fun j a => (item bs j,a)) ?_
  have arg := Fast.id (fun t : Slots ts => t.1.1.input)
    (fun t => .pair (env t.1) (row Data.atom (item ts t)))
  exact arg.fst.snd.pair arg.snd

end Instance
end KMST.RAM
