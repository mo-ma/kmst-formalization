import KMST.PrizeFlow.Survivor

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

/-! A band is common to all histories. Only its representatives
depend on the distribution row. The original partition is retained
for edge charges, while the retrospective partition changes after
each further connection. -/
namespace KMST.PrizeFlow
open Growth

structure Band where
  width : Rat
  original : Cash
  part : Cash

structure Frame where
  band : Band
  reps : List Nat

structure Row where
  frames : List Frame
  reps : List Nat
  prior : Nat → Rat

def Band.join (i : Input) (E : Set) (x : Band) :=
  {x with part := merge i x.part E 0}

def Band.count (i : Input) (E : Set) (x : Band) :=
  ((team i x.part).filter (hit x.part E)).length

def Band.drop (i : Input) (E : Set) (x : Band) :=
  (x.count i E : Rat) * x.width - x.width

def D (i : Input) (bs : List Band) (E : Set) := total (Band.drop i E) bs
def Joined (i : Input) (bs : List Band) (E : Set) :=
  ∀ x ∈ bs, 0 < x.count i E

def Frame.stage (E : Set) (x : Frame) : History.Stage :=
  ⟨x.band.width,x.reps,hit x.band.part E⟩

def Row.time (r : Row) (v : Nat) :=
  total (fun x => if v ∈ x.reps then x.band.width else 0) r.frames

def Row.labels (r : Row) (v : Nat) := if v ∈ r.reps then 0 else r.time v

def balance (s : Cash) (xs : List Nat) (v : Nat) :=
  if v ∈ xs then s.funds (s.color v) else 0

def account (i : Input) (s : Cash) (r : Row) :=
  History.exclude i.root (fun v => r.time v + balance s r.reps v)

def operation (i : Input) (s : Cash) (E : Set) (r : Row) : History.Operation where
  n := i.G.n
  root := i.root
  past := r.frames.map (Frame.stage E)
  live := r.reps.filter (hit s E)
  funds := balance s (r.reps.filter (hit s E))
  off := balance s (keep s E r.reps)

structure Aligned (i : Input) (s : Cash) (bs : List Band) (r : Row) : Prop where
  now : Team i s r.reps
  past : ∀ x ∈ r.frames, Team i x.band.part x.reps
  bands : r.frames.map Frame.band = bs
  order : r.frames.Pairwise (fun a b => b.reps ⊆ a.reps)
  persist : ∀ x ∈ r.frames, r.reps ⊆ x.reps

structure Chain (i : Input) (s shadow : Cash) (bs : List Band) : Prop where
  regular : ∀ x ∈ bs, Regular i x.part
  pos : ∀ x ∈ bs, 0 < x.width
  forward : bs.Pairwise (fun x y => Coarser x.part y.part)
  past : ∀ x ∈ bs, Coarser x.part s
  joins : ∀ x ∈ bs, Coarser shadow x.part
  follows : Coarser shadow s

variable {i : Input} {s shadow : Cash} {bs : List Band} {r : Row} {E : Set}
  {v u : Nat} {x : Frame}

theorem Aligned.mem (ok : Aligned i s bs r) (h : x ∈ r.frames) : x.band ∈ bs := by
  rw [← ok.bands];exact List.mem_map.mpr ⟨_,h,rfl⟩

theorem Aligned.count (ok : Aligned i s bs r) (h : x ∈ r.frames) (E : Set) :
    (x.stage E).inside.length = x.band.count i E := by
  have eq := ((ok.past _ h).incoming E).length_eq
  rw [List.length_map] at eq
  exact eq

theorem Aligned.drop (ok : Aligned i s bs r) (E : Set) :
    (operation i s E r).D = D i bs E := by
  let f := fun a : History.Stage => (a.inside.length : Rat) * a.width - a.width
  have eq : (operation i s E r).D = total f (r.frames.map (Frame.stage E)) := by
    unfold History.Operation.D History.windows History.decrease
    rw [total_map]
    exact (total_map f History.View.base _).symm.trans
      (congrArg (total f) (History.base_eq _))
  rw [eq,D,← ok.bands,total_map,total_map]
  apply total_congr
  intro a ha
  dsimp only [f,Band.drop]
  rw [ok.count ha]
  rfl

theorem Aligned.legal (ok : Aligned i s bs r) (chain : Chain i s shadow bs)
    (active : Joined i bs E) (pos : 0 < D i bs E) :
    (operation i s E r).Legal := by
  have forward := chain.forward
  rw [← ok.bands,List.pairwise_map] at forward
  have order : r.frames.Pairwise (fun x y =>
      y.reps ⊆ x.reps ∧ Coarser x.band.part y.band.part) :=
    List.pairwise_and_iff.mpr ⟨ok.order,forward⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,by rw [ok.drop];exact pos⟩
  · apply List.pairwise_map.mpr
    exact order.imp (fun h => ⟨h.1,fun _ yes => h.2.hit yes⟩)
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    have lt : 0 < (x.stage E).inside.length := by rw [ok.count hx];exact active _ (ok.mem hx)
    exact ⟨Rat.le_of_lt (chain.pos _ (ok.mem hx)),(ok.past _ hx).distinct,
      List.ne_nil_of_length_pos lt⟩
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact (ok.past _ hx).sub
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact (ok.past _ hx).root
  · intro a ha
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    exact fun _ h => ok.persist _ hx (List.mem_filter.mp h).1
  · exact fun _ h => ok.now.sub (List.mem_filter.mp h).1
  · intro u hu
    change 0 ≤ balance s (r.reps.filter (hit s E)) u
    change u ∈ r.reps.filter (hit s E) at hu
    rw [balance,if_pos hu]
    exact ok.now.reg.nn _ (ok.now.reg.index _ (ok.now.sub (List.mem_filter.mp hu).1))
  · intro u hu;exact if_neg hu

theorem balance_sum (s : Cash) {xs ys : List Nat} (nd : ys.Nodup) (distinct : xs.Nodup)
    (sub : xs ⊆ ys) : total (balance s xs) ys = total (fun v => s.funds (s.color v)) xs := by
  have eq := History.restrict_sum nd distinct (f := balance s xs)
    (fun u no => if_neg (fun hu => no (sub hu)))
  have same : (fun v => if History.inside xs v then balance s xs v else 0) = balance s xs := by
    funext v
    by_cases h : v ∈ xs <;> simp [History.inside,balance,h]
  rw [same] at eq
  rw [← eq]
  exact total_congr (fun _ hv => if_pos hv)

theorem Aligned.reaches (ok : Aligned i s bs r) (E : Set) :
    (operation i s E r).reaches = PrizeFlow.reaches i s E := by
  simp [History.Operation.reaches,operation,PrizeFlow.reaches,ok.now.root]

theorem Aligned.pool (ok : Aligned i s bs r) (leg : (operation i s E r).Legal) (b : Rat) :
    (operation i s E r).pool b = PrizeFlow.pool i s E (b * D i bs E) := by
  let op := operation i s E r
  have sub : op.live ⊆ op.ids := fun _ h => (leg.cover _).mpr (Or.inl h)
  have nd : op.live.Nodup := ok.now.distinct.sublist List.filter_sublist
  have sum : total op.funds op.ids = value i s (hit s E) :=
    (balance_sum s leg.geometry.distinct nd sub).trans (ok.now.funds _)
  change total op.funds op.ids + b * (operation i s E r).D = _
  rw [sum,ok.drop];rfl

theorem Aligned.frozen (ok : Aligned i s bs r) (leg : (operation i s E r).Legal) (b : Rat) :
    (operation i s E r).freeze b = PrizeFlow.frozen i s E (b * D i bs E) := by
  rw [History.Operation.freeze,ok.reaches,ok.pool leg];rfl

theorem Aligned.leftover (ok : Aligned i s bs r) (leg : (operation i s E r).Legal) (b : Rat) :
    (operation i s E r).leftover b = retained i s E (b * D i bs E) := by
  rw [History.Operation.leftover,ok.reaches,ok.pool leg];rfl

theorem old_time (i : Input) (s : Cash) (E : Set) (r : Row) (u : Nat) :
    History.original (operation i s E r).views u = r.time u := by
  let f := fun a : History.Stage => if u ∈ a.alive then a.width else 0
  unfold History.original History.held History.Operation.views
  rw [← total_map f History.View.base,History.base_eq]
  change total f (r.frames.map (Frame.stage E)) = _
  rw [total_map];rfl

theorem old_account (i : Input) (s : Cash) (E : Set) (r : Row) :
    (operation i s E r).oldAccount = account i s r := by
  funext u
  rw [History.Operation.oldAccount,account,History.exclude,History.exclude,History.previous,
    old_time]
  cases h : hit s E u <;> by_cases mem : u ∈ r.reps <;>
    simp [operation,balance,keep_iff,h,mem,Rat.add_zero]

end KMST.PrizeFlow
