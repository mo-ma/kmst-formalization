import KMSTRAM.SweepJob

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {G H : ι → Graph} {M : Nat} {us vs : ι → List Nat} {v r : ι → Nat}
  {a : ι → Tree} {es : ι → List Edge} {q : ι → KMST.Test.Scale}
  {E : ι → PrizeFlow.Set} {c : ι → PrizeFlow.Connection} {l : ι → PrizeFlow.Labels}

variable {s : ι → SweepJob} {a₀ : ι → Test.Slot} {o : ι → PrizeFlow.Labels}

theorem GraphRun.scale (h : GraphRun src x G) (root : Fast src x (fun j => .atom (r j)))
    (ht : Fast src x (fun j => heights (G j).n (l j))) (cell : Fast src x (fun j => gridCell (a₀ j)))
    (limit : ∀ j, (a₀ j).cap ≤ M) :
    ScaleRun src x G (fun j => (a₀ j).scale (r j) (l j)) M := by
  let vs j := List.range (G j).n
  let ix (m : Slots vs) := m.1
  have env := Fast.id (fun m : Slots vs => src m.1) (fun m => .pair (x m.1) (.atom (item vs m)))
  have s := h.vertices.slots h.space
  have value := ((env.fst.comp (ht.pull ix)).heightAt (h.order.pull ix) env.snd
    (fun m => List.mem_range.mp (item_mem vs m))).price s
  have low := (env.fst.comp (cell.fst.pull ix)).price s
  have high := (env.fst.comp (cell.snd.fst.pull ix)).price s
  refine ⟨h,root,ht,?_,cell.snd.fst,cell.snd.snd,limit⟩
  refine h.vertices.dfilter h.space (fun j => (a₀ j).active (l j)) ?_
  exact ((Decides.priceLE low value).and (Decides.price value high)).congr
    (fun _ => Test.Slot.mem.symm)

structure SweepRun (src : ι → List Nat) (x : ι → Data) (s : ι → SweepJob) (M : Nat) : Prop where
  graph : GraphRun src x (fun j => (s j).G)
  root : Fast src x (fun j => .atom (s j).root)
  ht : Fast src x (fun j => heights (s j).G.n (s j).now)
  oldHt : Fast src x (fun j => heights (s j).G.n (s j).prior)
  slots : Fast src x (fun j => row gridCell (s j).slots)
  limit : ∀ j, ∀ a ∈ (s j).slots, a.cap ≤ M
  graphs : ∀ {κ : Type} (ix : κ → ι) (n : κ → Nat),
    GraphSize (fun m => src (ix m)) (fun m => (s (ix m)).current (n m)) ∧
    GraphSize (fun m => src (ix m)) (fun m => (s (ix m)).old (n m))

namespace SweepRun
variable (h : SweepRun src x s M)
include h

theorem pull (ix : κ → ι) : SweepRun (fun m => src (ix m)) (fun m => x (ix m)) (fun m => s (ix m)) M :=
  ⟨h.graph.change ix (Fast.id _ _) (h.graph.space.pull ix),h.root.pull ix,h.ht.pull ix,
    h.oldHt.pull ix,h.slots.pull ix,fun m => h.limit (ix m),fun j => h.graphs (fun u => ix (j u))⟩

theorem room (n : ι → Nat) : Space src (fun j => (s j).state (x j) (n j)) := by
  obtain ⟨cur,old⟩ := h.graphs id n
  exact h.graph.space.extend ((Foot.atom _ _).pair (cur.foot.pair old.foot))

theorem answer (n : ι → Nat) : Foot src (fun j => optional connection ((s j).result (n j))) := by
  let o j := (s j).result (n j)
  let ix (m : Present o) := m.val
  have ok (m : Present o) := (s m.val).sound (n m.val) (payload_eq o m)
  exact Foot.opt (((h.graphs id n).1.pull ix).connectionFoot
    (fun m => (ok m).tree) (fun m => (ok m).allowed))

theorem scales (lt : ∀ j, n j < (s j).slots.length) {env : ι → Data}
    (arg : Fast src env (fun j => (s j).state (x j) (n j))) (space : Space src env) :
    ScaleRun src env (fun j => (s j).current (n j))
      (fun j => ((s j).slots[n j]'(lt j)).scale (s j).root (s j).now) M ∧
    ScaleRun src env (fun j => (s j).old (n j))
      (fun j => ((s j).slots[n j]'(lt j)).scale (s j).root (s j).prior) M := by
  obtain ⟨cur,prior⟩ := h.graphs id n
  have g : GraphRun src env (fun j => (s j).current (n j)) := ⟨arg.snd.snd.fst,cur.vertices,space⟩
  have b : GraphRun src env (fun j => (s j).old (n j)) := ⟨arg.snd.snd.snd,prior.vertices,space⟩
  have cell := (arg.fst.comp h.slots).nth arg.snd.fst (h.slots.len h.graph.space) lt
  have cap j := h.limit j _ (List.getElem_mem (lt j))
  exact ⟨g.scale (arg.fst.comp h.root) ((arg.fst.comp h.ht).congr
    (by intro j;rw [((s j).same (n j)).1])) cell cap,
    b.scale (arg.fst.comp h.root) ((arg.fst.comp h.oldHt).congr
    (by intro j;rw [((s j).same (n j)).2])) cell cap⟩

end SweepRun
end KMST.RAM
