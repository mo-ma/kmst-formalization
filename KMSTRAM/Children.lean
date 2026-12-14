import KMSTRAM.CandidateRun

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

variable {as : ι → List History.Stage} {vs₁ : ι → List History.View} {vw : ι → History.View}
  {ws : ι → List History.Window} {w : ι → History.Window} {bal : ι → Nat → Rat}
  {op : ι → History.Operation} {stg : ι → History.Stage}
variable {ys : ι → List Reassignment.Row} {ar : ι → Reassignment.Row} {m : ι → Nat}

theorem Fast.involved
    (views : Fast src x (fun j => row viewInfo (vs₁ j)))
    (live : Fast src x (fun j => row Data.atom (us j))) (room : Space src x)
    (key : Fast src x (fun j => .atom (v j))) :
    Decides src x (fun j => History.Involved (vs₁ j) (us j) (v j)) := by
  have all := views.dflatMap room (fun _ => Data.atom) (fun _ a => a.base.inside)
    (by exact (Fast.id _ _).snd.fst.snd.fst)
  exact ((Decides.mem key live (live.len room)).or (Decides.mem key all (all.dlen room))).congr
    (by simp [History.Involved])

theorem Fast.children (views : Fast src x (fun j => row viewInfo (op j).views))
    (live : Fast src x (fun j => row Data.atom (op j).live))
    (funds : Fast src x (fun j => heights (op j).n (op j).funds))
    (root : Fast src x (fun j => .atom (op j).root))
    (ord : Counter src x (fun j => (op j).n)) (room : Space src x) :
    Fast src x (fun j => row (weighted Data.atom) ((op j).children explicit.beta)) := by
  let xs j := List.range (op j).n
  let ix (m : Slots xs) := m.1
  have arg := Fast.id (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (.atom (item xs m)))
  have list := ord.run.range ord.bound
  have test := (arg.fst.comp (views.pull ix)).involved (arg.fst.comp (live.pull ix))
    (list.slots room) arg.snd
  have ids : Fast src x (fun j => row Data.atom (op j).ids) :=
    list.dfilter room (fun j v => decide (History.Involved (op j).views (op j).live v))
      (test.congr (by simp [ix,xs]))
  have h : WindowsRun src x (fun j => (op j).n) (fun j => History.windows (op j).views)
      (fun j => (op j).ids) (fun j => (op j).funds) :=
    ⟨room,ord,views.windows room,ids,funds,fun _ _ h => (List.mem_filter.mp h).1⟩
  have reaches : Decides src x (fun j => (op j).reaches) :=
    (Decides.mem root live (live.len room)).congr (by simp [History.Operation.reaches])
  have single : Fast src x (fun j => weighted Data.atom ⟨(op j).root,1⟩) :=
    root.pair (Fast.fixed _ _ (fraction 1))
  exact reaches.select (row (weighted Data.atom)) single.one h.choices

theorem beta_hi : explicit.beta ≤ 1 := parameters_valid.beta_bounds.2

namespace UnionRun
variable (h : UnionRun src x i s E)
include h

theorem children (data : Fast src x (fun j => rowData (i j).G.n (r j)))
    (ok : ∀ j, Aligned (i j) (s j) (bs j) (r j)) :
    Fast src x (fun j => row (weighted Data.atom)
      ((PrizeFlow.operation (i j) (s j) (E j) (r j)).children explicit.beta)) := by
  let act j := PrizeFlow.operation (i j) (s j) (E j) (r j)
  let vs j := (i j).vertices
  let ix (m : Slots vs) := m.1
  have live := h.touched data.snd.fst (fun j => (ok j).now.sub)
  have arg := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have val := (h.slots h.vertices).balance (fun m => (ok m.1).now.reg)
    (arg.fst.comp (live.pull ix)) arg.snd (item_mem vs)
  have amount := h.vertices.map (h.vertices.len h.space) fraction (fun j => (act j).funds) val.run
  exact Fast.children (op := act) (h.views data ok) live amount h.node h.orderRun h.space

theorem extend (data : Fast src x (fun j => rowData (i j).G.n (r j)))
    (ok : ∀ j, Aligned (i j) (s j) (bs j) (r j))
    (legal : ∀ j, (PrizeFlow.operation (i j) (s j) (E j) (r j)).Legal) :
    Fast src x (fun j => row (weighted (rowData (i j).G.n))
      (History.extend (PrizeFlow.operation (i j) (s j) (E j))
        (PrizeFlow.revise (i j) (s j) (E j)) explicit.beta (r j))) := by
  let xs j := (PrizeFlow.operation (i j) (s j) (E j) (r j)).children explicit.beta
  let ix (m : Slots xs) := m.1
  have arg := Fast.id (fun m : Slots xs => src m.1)
    (fun m => .pair (x m.1) (weighted Data.atom (item xs m)))
  have list := h.children data ok
  have revised := (h.inside list).revise (arg.fst.comp (data.pull ix)) (fun m => ok m.1) arg.snd.fst
    (fun m => legal m.1) (fun m => ((legal m.1).law PrizeFlow.beta_pos beta_hi).2.2 _ (item_mem xs m))
  exact list.pushRow h.space (fun j => (i j).G.n)
    (fun j => PrizeFlow.revise (i j) (s j) (E j) (r j)) revised

end UnionRun
end KMST.RAM
