import KMSTRAM.Resource

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

structure Stage {ι : Type} (src : ι → List Nat) (x : ι → Data)
    (i : ι → Input) (p : ι → Form) (t : ι → Rat) (h : ι → Param.History) : Prop where
  input : Problem src x i
  price : Fast src x (fun j => form (p j))
  sample : Fraction src x t
  past : Fast src x (fun j => history (i j).G.n (h j))

namespace Stage

variable {ι κ α : Type} {src : ι → List Nat} {x : ι → Data}
  {i : ι → Input} {p : ι → Form} {t : ι → Rat} {h : ι → Param.History}
  {v : ι → Nat} {xs : ι → List α} {e : α → Data}

theorem space (r : Stage src x i p t h) : Space src x := r.input.space

theorem change (r : Stage src x i p t h) (ix : κ → ι) {y : κ → Data}
    (prev : Fast (fun l => src (ix l)) y (fun l => x (ix l)))
    (s : Space (fun l => src (ix l)) y) :
    Stage (fun l => src (ix l)) y (fun l => i (ix l)) (fun l => p (ix l))
      (fun l => t (ix l)) (fun l => h (ix l)) :=
  ⟨(r.input.pull ix).comp prev s,prev.comp (r.price.pull ix),
    (r.sample.pull ix).comp prev,prev.comp (r.past.pull ix)⟩

theorem slots (r : Stage src x i p t h) (l : Fast src x (fun j => row e (xs j))) :
    Stage (fun j : Slots xs => src j.1) (fun j => .pair (x j.1) (e (item xs j)))
      (fun j => i j.1) (fun j => p j.1) (fun j => t j.1) (fun j => h j.1) :=
  r.change (fun j : Slots xs => j.1) (Fast.id _ _).fst (l.slots r.space)

theorem evaluated (r : Stage src x i p t h) :
    Fraction src x (fun j => (point (i j) (p j) (t j)).price) := by
  have q := r.price.eval r.sample r.space
  have test := Decides.priceLE (.const _ _ 0) q
  refine Fast.price ?_ r.space
  refine (test.branch q.run (Fast.fixed _ _ (fraction 0))).congr ?_
  intro j
  simp only [point]
  split <;> rfl

theorem budgetTest (r : Stage src x i p t h) (key : Fast src x (fun j => .atom (v j))) :
    Decides src x (fun j => mass ((h j).eval (t j)).trace
      (owner (point (i j) (p j) (t j)) (v j)) < (point (i j) (p j) (t j)).price) := by
  have formRun := Fast.ownedAmount r.input r.past.snd.fst key
  have cost := formRun.eval r.sample r.space
  exact (Decides.price cost r.evaluated).congr (by intro j;rw [amount_eval];rfl)

theorem eligible (r : Stage src x i p t h) (key : Fast src x (fun j => .atom (v j))) :
    Decides src x (fun j => Growth.eligible (point (i j) (p j) (t j))
      ((h j).eval (t j)) (v j)) := by
  have fixed := r.input.fixed
  have must := Decides.mem key fixed (fixed.len r.space)
  exact (must.or (r.budgetTest key)).congr (by intro j;simp [Growth.eligible];rfl)

theorem leader (r : Stage src x i p t h) (key : Fast src x (fun j => .atom (v j))) :
    Fast src x (fun j => optional Data.atom (Growth.leader (point (i j) (p j) (t j))
      ((h j).eval (t j)) (v j))) := by
  let vs j := priority (i j)
  have list := r.input.priority
  refine list.find (list.len r.space) (fun j u =>
    ((h j).color u == v j) && Growth.eligible (point (i j) (p j) (t j)) ((h j).eval (t j)) u) ?_
  let ix (j : Slots vs) := j.1
  have arg := Fast.id (fun j : Slots vs => src j.1)
    (fun j => .pair (x j.1) (.atom (item vs j)))
  have sub := r.slots list
  have valid (j : Slots vs) : item vs j < (i j.1).G.n := by
    have mem := item_mem vs j
    rcases List.mem_cons.mp mem with eq|mem
    · rw [eq];exact (i j.1).validRoot
    rcases List.mem_append.mp mem with hl|hr
    · exact List.mem_range.mp (List.mem_filter.mp hl).1
    exact List.mem_range.mp hr
  have color := sub.past.fst.labelAt sub.input.order arg.snd valid
  have eq := Decides.eq color (arg.fst.comp (key.pull ix))
  exact (eq.and (sub.eligible arg.snd)).congr (by simp [ix,vs])

theorem active (r : Stage src x i p t h) :
    Fast src x (fun j => row Data.atom (Param.active (i j) (p j) (t j) (h j))) := by
  let vs j := (i j).vertices
  have list := r.input.vertices
  refine list.filter (list.len r.space) (fun j v => Growth.leader
    (point (i j) (p j) (t j)) ((h j).eval (t j)) ((h j).color v) == some v) ?_
  have sub := r.slots list
  have arg := Fast.id (fun j : Slots vs => src j.1) (fun j => .pair (x j.1) (.atom (item vs j)))
  have col := sub.past.fst.labelAt sub.input.order arg.snd (fun j => List.mem_range.mp (item_mem vs j))
  have hit := (sub.leader col).optList
  refine (Decides.mem arg.snd hit (hit.len sub.space)).congr ?_
  intro j
  simp only [vs,beq_iff_eq,Option.mem_toList]

theorem active_valid (i : Input) (p : Form) (t : Rat) (h : Param.History) :
    ∀ v ∈ Param.active i p t h, v < i.G.n :=
  fun _ hv => List.mem_range.mp (List.mem_filter.mp hv).1

theorem oneSite (r : Stage src x i p t h)
    (vRun : Fast src x (fun j => .atom (v j))) (valid : ∀ j, v j < (i j).G.n) :
    Fast src x (fun j => siteData (i j).G.n (site ((h j).eval 0) (v j))) := by
  let vs j := (i j).vertices
  have list := r.input.vertices
  have c := r.past.fst.labelAt r.input.order vRun valid
  refine vRun.pair (list.filter (list.len r.space) (fun j =>
    (site ((h j).eval 0) (v j)).side) ?_)
  let ix (j : Slots vs) := j.1
  have arg := Fast.id (fun j : Slots vs => src j.1) (fun j => .pair (x j.1) (.atom (item vs j)))
  have sub := r.slots list
  have col := sub.past.fst.labelAt sub.input.order arg.snd (fun j => List.mem_range.mp (item_mem vs j))
  exact (Decides.eq col (arg.fst.comp (c.pull ix))).congr
    (by intro j;simp [site,ix,vs,History.eval])

theorem sites (r : Stage src x i p t h) :
    Fast src x (fun j => row (siteData (i j).G.n)
      (Param.sites (h j) (Param.active (i j) (p j) (t j) (h j)))) := by
  let ls j := Param.active (i j) (p j) (t j) (h j)
  have list := r.active
  refine list.dmap (list.len r.space) (fun j => siteData (i j).G.n)
    (fun j => site ((h j).eval 0)) ?_
  have arg := Fast.id (fun j : Slots ls => src j.1) (fun j => .pair (x j.1) (.atom (item ls j)))
  exact (r.slots list).oneSite arg.snd (fun j => active_valid _ _ _ _ _ (item_mem ls j))

end Stage
end KMST.RAM
