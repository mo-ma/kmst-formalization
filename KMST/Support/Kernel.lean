import KMST.Growth.Degree

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Construct a nontrivial rational dependence by eliminating one
coordinate at a time. Each reduced column carries its original column,
so back substitution needs no equality test on histories. -/
namespace KMST.Support
open Growth

structure Weight (α : Type) where
  item : α
  mass : Rat

structure Column (α : Type) where
  src : α
  vec : List Rat

variable {α β : Type}

def avg (ds : List (Weight α)) (f : α → Rat) :=
  total (fun d => d.mass * f d.item) ds

def Weight.map (f : α → β) (d : Weight α) : Weight β := ⟨f d.item,d.mass⟩

theorem avg_map (ds : List (Weight α)) (f : α → β) (g : β → Rat) :
    avg (ds.map (Weight.map f)) g = avg ds (fun a => g (f a)) := total_map _ _ _

theorem avg_sub (ds : List (Weight α)) (f g : α → Rat) (c : Rat) :
    avg ds (fun a => f a - c * g a) = avg ds f - c * avg ds g := by
  induction ds with
  | nil => simp only [avg,total];grind
  | cons d ds ih => simp only [avg,total] at ih ⊢;grind

def head (x : Column α) := x.vec.headD 0

def pivot : List (Column α) → Option (Column α × List (Column α))
  | [] => none
  | x::xs =>
    if head x = 0 then
      (pivot xs).map (fun p => (p.1,x::p.2))
    else some (x,xs)

theorem no_pivot {xs : List (Column α)} (noneFound : pivot xs = none) :
    ∀ x ∈ xs, head x = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [pivot] at noneFound
    split at noneFound
    · exact List.forall_mem_cons.mpr ⟨by assumption,ih (Option.map_eq_none_iff.mp noneFound)⟩
    · contradiction

theorem pivot_spec {xs : List (Column α)} {p : Column α} {ys : List (Column α)}
    (found : pivot xs = some (p,ys)) : head p ≠ 0 ∧ (p::ys).Perm xs := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons x xs ih =>
    rw [pivot] at found
    split at found
    · obtain ⟨⟨a,as⟩,eq,pr⟩ := Option.map_eq_some_iff.mp found
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj pr
      obtain ⟨hne,perm⟩ := ih eq
      exact ⟨hne,(List.Perm.swap _ _ _).trans (perm.cons _)⟩
    · cases found
      exact ⟨by assumption,List.Perm.refl _⟩

def drop (x : Column α) : Column (Column α) := ⟨x,x.vec.tail⟩

def reduce (p x : Column α) : Column (Column α) :=
  ⟨x,List.zipWith (fun b a => b - a / head p * head x) x.vec.tail p.vec.tail⟩

def kernel : Nat → {α : Type} → List (Column α) → List (Weight α)
  | 0,_,[] => []
  | 0,_,x::xs => ⟨x.src,1⟩ :: xs.map (fun y => ⟨y.src,0⟩)
  | n+1,_,xs =>
    match pivot xs with
    | none => (kernel n (xs.map drop)).map (Weight.map Column.src)
    | some (p,ys) =>
      let ds := kernel n (ys.map (reduce p))
      ⟨p.src,-(avg ds head / head p)⟩ :: ds.map (Weight.map Column.src)

def pack (fs : List (α → Rat)) (a : α) : Column α := ⟨a,fs.map (fun f => f a)⟩

def Ready (fs : List (α → Rat)) (xs : List (Column α)) :=
  ∀ x ∈ xs, x.vec = fs.map (fun f => f x.src)

structure Depend (fs : List (α → Rat)) (xs : List (Column α)) (ds : List (Weight α)) : Prop where
  perm : (ds.map Weight.item).Perm (xs.map Column.src)
  pos : ∃ d ∈ ds, 0 < d.mass
  zero : ∀ f ∈ fs, avg ds f = 0

variable {f : α → Rat} {fs : List (α → Rat)} {xs : List (Column α)} {p : Column α}

theorem Ready.head_eq (ok : Ready (f::fs) xs) {x : Column α} (hx : x ∈ xs) :
    head x = f x.src := by simp [head,ok x hx]

theorem Ready.drop (ok : Ready (f::fs) xs) :
    Ready (fs.map (fun g x => g (Column.src x))) (xs.map Support.drop) := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  simp [Support.drop,ok a ha,Function.comp_def]

def adjusted (f : α → Rat) (p : Column α) (g : α → Rat) (x : Column α) :=
  g x.src - g p.src / f p.src * f x.src

theorem Ready.reduce (ok : Ready (f::fs) (p::xs)) :
    Ready (fs.map (adjusted f p)) (xs.map (Support.reduce p)) := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  have hp := ok.head_eq List.mem_cons_self
  have ha' := ok.head_eq (List.mem_cons_of_mem _ ha)
  simp only [Support.reduce,hp,ha',ok _ List.mem_cons_self,ok _ (List.mem_cons_of_mem _ ha),
    List.map_cons,List.tail_cons,List.map_map,Function.comp_def]
  clear ok
  induction fs with
  | nil => rfl
  | cons g fs ih => rw [List.map_cons,List.map_cons,List.map_cons,List.zipWith_cons_cons,ih];rfl

theorem positive_map {ds : List (Weight α)} (f : α → β) (pos : ∃ d ∈ ds, 0 < d.mass) :
    ∃ d ∈ ds.map (Weight.map f), 0 < d.mass := by
  obtain ⟨d,hd,h⟩ := pos
  exact ⟨_,List.mem_map.mpr ⟨_,hd,rfl⟩,h⟩

theorem avg_congr {ds : List (Weight α)} {g : α → Rat}
    (eq : ∀ a ∈ ds.map Weight.item, f a = g a) : avg ds f = avg ds g := by
  apply total_congr
  intro d hd
  rw [eq _ (List.mem_map.mpr ⟨_,hd,rfl⟩)]

theorem lift_drop {ds : List (Weight (Column α))}
    (ok : Ready (f::fs) xs) (noneFound : pivot xs = none)
    (dep : Depend (fs.map (fun g x => g (Column.src x))) (xs.map drop) ds) :
    Depend (f::fs) xs (ds.map (Weight.map Column.src)) := by
  have perm : (ds.map Weight.item).Perm xs := by
    simpa [List.map_map,Function.comp_def,drop] using dep.perm
  refine ⟨?_,positive_map _ dep.pos,?_⟩
  · simpa only [List.map_map,Function.comp_def,Weight.map] using perm.map Column.src
  intro g hg
  rw [avg_map]
  rcases List.mem_cons.mp hg with rfl|hg
  · apply total_zero
    intro d hd
    have mem := perm.mem_iff.mp (List.mem_map.mpr ⟨d,hd,rfl⟩)
    dsimp only
    rw [← ok.head_eq mem,no_pivot noneFound _ mem,Rat.mul_zero]
  · exact dep.zero _ (List.mem_map.mpr ⟨_,hg,rfl⟩)

theorem lift_reduce {ds : List (Weight (Column α))}
    (ok : Ready (f::fs) (p::xs)) (ne : head p ≠ 0)
    (dep : Depend (fs.map (adjusted f p)) (xs.map (reduce p)) ds) :
    Depend (f::fs) (p::xs)
      (⟨p.src,-(avg ds head / head p)⟩ :: ds.map (Weight.map Column.src)) := by
  have perm : (ds.map Weight.item).Perm xs := by
    simpa [List.map_map,Function.comp_def,reduce] using dep.perm
  have hp := ok.head_eq List.mem_cons_self
  have hv : avg ds head = avg ds (fun x => f x.src) := by
    apply avg_congr
    intro x hx
    exact ok.head_eq (List.mem_cons_of_mem _ (perm.mem_iff.mp hx))
  refine ⟨?_,?_,?_⟩
  · rw [List.map_cons,List.map_cons]
    apply List.Perm.cons
    simpa only [List.map_map,Function.comp_def,Weight.map] using perm.map Column.src
  · obtain ⟨d,hd,pos⟩ := positive_map Column.src dep.pos
    exact ⟨d,List.mem_cons_of_mem _ hd,pos⟩
  intro g hg
  change -(avg ds head / head p) * g p.src + avg (ds.map (Weight.map Column.src)) g = 0
  rw [avg_map]
  rcases List.mem_cons.mp hg with rfl|hg
  · have := Rat.div_mul_cancel (a := avg ds head) ne
    grind
  · have adj := dep.zero _ (List.mem_map.mpr ⟨g,hg,rfl⟩)
    unfold adjusted at adj
    rw [avg_sub,← hv,← hp] at adj
    have swap : g p.src / head p * avg ds head = avg ds head / head p * g p.src := by
      rw [Rat.div_def,Rat.div_def];grind
    grind

theorem kernel_spec (ok : Ready fs xs) (large : fs.length < xs.length) :
    Depend fs xs (kernel fs.length xs) := by
  generalize hn : fs.length = n
  induction n generalizing α fs xs with
  | zero =>
    have empty := List.eq_nil_of_length_eq_zero hn
    subst fs
    cases xs with
    | nil => contradiction
    | cons x xs =>
      refine ⟨?_,⟨⟨x.src,1⟩,List.mem_cons_self,by change (0:Rat)<1;decide⟩,by simp⟩
      simp [kernel,Function.comp_def]
  | succ n ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      have h : fs.length = n := Nat.succ.inj hn
      rw [kernel]
      cases hit : pivot xs with
      | none =>
        exact lift_drop ok hit (ih ok.drop (by simp only [List.length_map];simp at large;omega)
          (by rw [List.length_map,h]))
      | some pair =>
        obtain ⟨p,ys⟩ := pair
        obtain ⟨ne,perm⟩ := pivot_spec hit
        have ready : Ready (f::fs) (p::ys) := fun x hx => ok _ (perm.mem_iff.mp hx)
        have eq := perm.length_eq
        have shorter : fs.length < ys.length := by
          simp only [List.length_cons] at eq large;omega
        have dep := lift_reduce ready ne
          (ih ready.reduce (by simpa only [List.length_map] using shorter)
            (by rw [List.length_map,h]))
        exact ⟨dep.perm.trans (perm.map Column.src),dep.pos,dep.zero⟩

def direction (fs : List (α → Rat)) (xs : List α) :=
  kernel fs.length (xs.map (pack fs))

theorem direction_spec {xs : List α} (large : fs.length < xs.length) :
    let ds := direction fs xs
    (ds.map Weight.item).Perm xs ∧ (∃ d ∈ ds, 0 < d.mass) ∧ ∀ f ∈ fs, avg ds f = 0 := by
  have ok : Ready fs (xs.map (pack fs)) := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    rfl
  have dep := kernel_spec ok (by rwa [List.length_map])
  exact ⟨by simpa [pack,Function.comp_def,direction] using dep.perm,dep.pos,dep.zero⟩

end KMST.Support
