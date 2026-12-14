import KMSTRAM.Winner

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM.Stage
open Growth Param Search
set_option autoImplicit false

variable {ι : Type} {src : ι → List Nat} {x : ι → Data}
  {i : ι → Input} {p : ι → Form} {t : ι → Rat} {h : ι → Param.History}
  {a : ι → Resource}

theorem recolor (r : Stage src x i p t h) (res : Fast src x (fun j => resource (a j)))
    (mem : ∀ j, a j ∈ (i j).resources) :
    Fast src x (fun j => labels (i j).G.n (Growth.recolor (h j).color (a j))) := by
  refine res.byResource ?_ ?_
  · let ix (j : Edges a) := j.val
    let ed (j : Edges a) := resourceEdge (a j.val)
    have ends (j : Edges a) := by
      have q := mem j.val
      rw [edge_case j.property] at q
      exact (i j.val).G.endpoints (ed j) (by simpa [ed,Input.resources] using q)
    have arg := Fast.id (fun j : Edges a => src j.val) (fun j => .pair (x j.val) (edge (ed j)))
    have col := arg.fst.comp (r.past.fst.pull ix)
    have sz := r.input.order.pull ix
    have left := col.labelAt sz arg.snd.fst (fun j => (ends j).1)
    have right := col.labelAt sz arg.snd.snd.fst (fun j => (ends j).2)
    let vs (j : Edges a) := (i j.val).vertices
    let env (j : Edges a) := Data.pair (x j.val) (edge (ed j))
    have list := arg.fst.comp (r.input.vertices.pull ix)
    have len := (r.input.vertices.len r.space).pull ix
    have change := list.map len Data.atom
      (fun j => Growth.recolor (h j.val).color (.edge (ed j))) (by
        let fst (l : Slots vs) := l.1
        have cur := Fast.id (fun l : Slots vs => src l.1.val)
          (fun l => .pair (env l.1) (.atom (item vs l)))
        have c := (cur.fst.comp (col.pull fst)).labelAt (sz.pull fst)
          cur.snd (fun l => List.mem_range.mp (item_mem vs l))
        have test := Decides.eq c (cur.fst.comp (right.pull fst))
        refine (test.branch (cur.fst.comp (left.pull fst)) c).congr ?_
        intro l
        dsimp only [ix,fst,vs,Growth.recolor]
        split <;> rfl)
    refine change.congr ?_
    intro j
    conv => rhs;dsimp only;rw [edge_case j.property]
    rfl
  · let ix (j : Payers a) := j.val
    have arg := Fast.id (fun j : Payers a => src j.val)
      (fun j => .pair (x j.val) (.atom (getPayer (a j.val))))
    refine (arg.fst.comp (r.past.fst.pull ix)).congr ?_
    intro j
    rw [payer_case j.property]
    rfl

def recorded (a : Resource) (es : List Edge) : List Edge :=
  match a with
  | .edge e => e :: es
  | .payer _ => es

theorem edges (r : Stage src x i p t h) (res : Fast src x (fun j => resource (a j))) :
    Fast src x (fun j => row edge (recorded (a j) (h j).recorded)) := by
  have prev := r.past.snd.snd.fst
  refine res.byResource ?_ ?_
  · let ix (j : Edges a) := j.val
    have arg := Fast.id (fun j : Edges a => src j.val)
      (fun j => .pair (x j.val) (edge (resourceEdge (a j.val))))
    have push := Fast.cons (a := fun j : Edges a => resourceEdge (a j.val)) arg.snd
      (arg.fst.comp (prev.pull ix)) ((prev.len r.space).pull ix)
    refine push.congr ?_
    intro j
    conv => rhs;dsimp only;rw [edge_case j.property]
    rfl
  let ix (j : Payers a) := j.val
  have arg := Fast.id (fun j : Payers a => src j.val)
    (fun j => .pair (x j.val) (.atom (getPayer (a j.val))))
  refine (arg.fst.comp (prev.pull ix)).congr ?_
  intro j
  rw [payer_case j.property]
  rfl

theorem fire (r : Stage src x i p t h) (res : Fast src x (fun j => resource (a j)))
    (mem : ∀ j, a j ∈ (i j).resources) :
    Fast src x (fun j => history (i j).G.n (Param.fire (i j) (p j) (t j) (h j) (a j))) := by
  let d j := times (i j) (p j) (t j) (h j) (a j)
  let ls j := Param.active (i j) (p j) (t j) (h j)
  let sites j := Param.sites (h j) (ls j)
  have val := r.delay res mem
  have list := r.sites
  have extra := list.dmap (list.dlen r.space) (fun j => charge (i j).G.n)
    (fun j c => (c,d j)) (by
      let ix (m : Slots sites) := m.1
      have arg := Fast.id (fun m : Slots sites => src m.1)
        (fun m => .pair (x m.1) (siteData (i m.1).G.n (item sites m)))
      exact arg.snd.pair (arg.fst.comp (val.pull ix)))
  have trace := extra.dappend r.past.snd.fst r.space
  have phase := r.past.fst.pair (r.active.pair val)
  have prev := r.past.snd.snd.snd
  have phases := Fast.dcons (e := fun j => interval (i j).G.n)
    (a := fun j => ⟨(h j).color,ls j,d j⟩) phase prev (prev.dlen r.space)
  exact (r.recolor res mem).pair (trace.pair ((r.edges res).pair phases))

def update (i : Input) (p : Form) (t : Rat) (h : Param.History) : Param.History :=
  match Param.winner i p t h with
  | none => h
  | some a => Param.fire i p t h a

theorem move (r : Stage src x i p t h) :
    Fast src x (fun j => history (i j).G.n (update (i j) (p j) (t j) (h j))) := by
  let v (j : ι) := Param.winner (i j) (p j) (t j) (h j)
  have chosen := r.winner
  refine chosen.isSome.casesOn ?_ ?_
  · let ix (l : Present v) := l.val
    have arg := Fast.id (fun l : Present v => src l.val)
      (fun l => .pair (x l.val) (resource (payloadOf v l)))
    have sub := r.change ix arg.fst (chosen.present r.space)
    have got := sub.fire arg.snd (fun l => selected_mem (payload_eq v l))
    have pick := (chosen.pull ix).get (fun l => l.property)
    refine (((Fast.id _ _).pair pick).comp got).congr ?_
    intro l
    have eq : Param.winner (i l.val) (p l.val) (t l.val) (h l.val) =
        some (payloadOf v l) := payload_eq v l
    conv => rhs;dsimp only;rw [update,eq]
  · let ix (l : {j // ¬(v j).isSome}) := l.val
    refine (r.past.pull ix).congr ?_
    intro l
    have eq : Param.winner (i l.val) (p l.val) (t l.val) (h l.val) = none :=
      Option.not_isSome_iff_eq_none.mp l.property
    rw [update,eq]

end KMST.RAM.Stage
