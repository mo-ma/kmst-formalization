import KMSTRAM.Removal

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {a b : ι → Tree} {v : ι → Nat} {cs ds hs : ι → List Site} {c : ι → Site}
  {z vs : ι → List Nat} {g : ι → Closure.Gap} {gs : ι → List Closure.Gap}

open Closure

variable {u w : ι → Input} {f : ι → Edge} {move : ι → Move}

theorem raw_inside (a : Input) : Inside a.G.n (Growth.raw a) :=
  ⟨fun _ h => List.mem_range.mp h,fun f hf => a.G.endpoints f (((run_spec a).1.tight f hf).1)⟩

theorem Problem.side (r : Problem src x i) (q : Problem src x u)
    (same : ∀ j, (u j).G.n = (i j).G.n) (valid : ∀ j, (i j).fixed ⊆ (i j).vertices) :
    Fast src x (fun j => row (gapData (i j).G.n) (Bridge.side (i j) (u j))) := by
  have idle : Fast src x (fun j => row (siteData (i j).G.n) (Growth.inactive (u j))) :=
    q.inactive.congr (by intro j;rw [same])
  have family := r.core.dappend idle r.space
  have inside (j : ι) : Inside (i j).G.n (Growth.raw (u j)) := by rw [← same];exact raw_inside _
  have ok (j : ι) : ∀ v ∈ (i j).fixed, v < (i j).G.n :=
    fun _ hv => List.mem_range.mp (valid j hv)
  have l := q.raw.removeList family r.fixed idle r.refined r.order r.space inside ok
  have h := q.raw.removeList family r.fixed r.refined idle r.order r.space inside ok
  exact l.dappend h r.space

theorem Problem.endpoints (r : Problem src x i) (b : Fast src x (fun j => tree (a j)))
    (l : Fast src x (fun j => row (siteData (i j).G.n) (hs j)))
    (d : Fast src x (fun j => row (siteData (i j).G.n) (ds j)))
    (e : Fast src x (fun j => edge (f j))) :
    Fast src x (fun j => row (gapData (i j).G.n)
      (Bridge.endpoints (i j) (a j) (hs j) (ds j) (f j))) := by
  have z := r.fixed
  have keep := Fast.cons (a := fun j => (f j).v) e.snd.fst z (z.len r.space)
  let p j := Gap.mk (a j) (ds j) (hs j) (i j).fixed (f j).v
  let q j := Gap.mk (a j) (ds j) (hs j) ((f j).v :: (i j).fixed) (f j).u
  let enc j := gapData (i j).G.n
  have last := Fast.dsingle (e := enc) (u := q) (b.pair (d.pair (l.pair (keep.pair e.fst))))
  exact Fast.dcons (e := enc) (a := p) (b.pair (d.pair (l.pair (z.pair e.snd.fst))))
    last (Bound.const _ 1)

theorem Problem.across (r : Problem src x i) (h : Fast src x (fun j => moveData (move j))) :
    Fast src x (fun j => row (gapData (i j).G.n)
      (Bridge.across (i j) (Bridge.core (i j)) (Bridge.refined (i j)) (move j))) := by
  have l := r.endpoints h.fst r.core r.refined h.snd.snd
  have u := r.endpoints (h.dest r.space) r.core r.refined h.snd.fst
  exact l.dappend u r.space

theorem Problem.middle (r : Problem src x i) (l : Fast src x (fun j => tree (a j)))
    (h : Fast src x (fun j => tree (b j))) (ha : ∀ j, Inside (i j).G.n (a j))
    (hb : ∀ j, Inside (i j).G.n (b j)) :
    Fast src x (fun j => row (gapData (i j).G.n) (Bridge.middle (i j) (a j) (b j))) := by
  let ms j := Closure.transform (a j) (b j) (Bridge.core (i j))
  let ix (m : Slots ms) := m.1
  have movesRun := l.transform h r.core r.order r.space ha hb
  have arg := Fast.id (fun m : Slots ms => src m.1) (fun m => .pair (x m.1) (moveData (item ms m)))
  have sub := (r.pull ix).comp arg.fst (movesRun.slots r.space)
  exact movesRun.dflatMap r.space (fun j => gapData (i j).G.n)
    (fun j => Bridge.across (i j) (Bridge.core (i j)) (Bridge.refined (i j))) (sub.across arg.snd)

theorem Problem.route (r : Problem src x i) (l : Problem src x u) (h : Problem src x w)
    (lo : ∀ j, (u j).G.n = (i j).G.n) (hi : ∀ j, (w j).G.n = (i j).G.n)
    (valid : ∀ j, (i j).fixed ⊆ (i j).vertices) :
    Fast src x (fun j => row (gapData (i j).G.n) (Bridge.route (i j) (u j) (w j))) := by
  have a := r.side l lo valid
  have b := r.middle l.raw h.raw (by intro j;rw [← lo];exact raw_inside _)
    (by intro j;rw [← hi];exact raw_inside _)
  exact (a.dappend b r.space).dappend (r.side h hi valid) r.space

theorem side_ok {a b : Input} {p : Gap} (valid : a.fixed ⊆ a.vertices)
    (same : b.G.n = a.G.n) (mem : p ∈ Bridge.side a b) : GapOK a.G.n p := by
  have inside : Inside a.G.n (Growth.raw b) := by rw [← same];exact raw_inside _
  have ok : ∀ v ∈ a.fixed, v < a.G.n := fun _ hv => List.mem_range.mp (valid hv)
  exact (List.mem_append.mp mem).elim (remove_ok inside ok) (remove_ok inside ok)

theorem endpoints_ok {a : Input} {F : Tree} {p : Gap} {H D : List Site} {e : Edge}
    (valid : a.fixed ⊆ a.vertices) (inside : Inside a.G.n F)
    (ends : e.u < a.G.n ∧ e.v < a.G.n) (mem : p ∈ Bridge.endpoints a F H D e) : GapOK a.G.n p := by
  have ok : ∀ v ∈ a.fixed, v < a.G.n := fun _ hv => List.mem_range.mp (valid hv)
  simp only [Bridge.endpoints,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl
  · exact ⟨inside,ok,ends.2⟩
  · exact ⟨inside,List.forall_mem_cons.mpr ⟨ends.2,ok⟩,ends.1⟩

theorem route_ok {a b c : Input} {p : Gap} (valid : a.fixed ⊆ a.vertices)
    (lo : b.G.n = a.G.n) (hi : c.G.n = a.G.n) (mem : p ∈ Bridge.route a b c) :
    GapOK a.G.n p := by
  rcases List.mem_append.mp mem with left|right
  · rcases List.mem_append.mp left with side|mid
    · exact side_ok valid lo side
    obtain ⟨m,hm,hp⟩ := List.mem_flatMap.mp mid
    have f : Inside a.G.n (Growth.raw b) := by rw [← lo];exact raw_inside _
    have g : Inside a.G.n (Growth.raw c) := by rw [← hi];exact raw_inside _
    have ok := moves_ok f g hm
    exact (List.mem_append.mp hp).elim (endpoints_ok valid ok.left ok.add)
      (endpoints_ok valid ok.right ok.drop)
  · exact side_ok valid hi right

end KMST.RAM
