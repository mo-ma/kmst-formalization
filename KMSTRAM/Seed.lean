import KMSTRAM.Grow

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Seed WordRAM
set_option autoImplicit false

theorem Fast.grow {ι : Type} {inst : ι → Instance} {x : ι → Data} {r : ι → Nat}
    (g : Fast (fun i => (inst i).input) x (fun i => graph (inst i).G))
    (k : Fast (fun i => (inst i).input) x (fun i => .atom (inst i).k))
    (root : Fast (fun i => (inst i).input) x (fun i => .atom (r i))) :
    Fast (fun i => (inst i).input) x (fun i => tree (fromRoot (inst i).G (inst i).k (r i)).1) := by
  let src (i : ι) := (inst i).input
  let n (i : ι) := (inst i).k-1
  let state (i : ι) (j : Nat) := (Seed.grow (inst i).G j ⟨[r i],[]⟩).1
  have cap := (Instance.nBound.mono Instance.cap).pull inst
  have bound : Bound src n := cap.mono (fun _ => Nat.sub_le _ _)
  have steps := k.sub (Fast.const _ _ 1) cap
  have one := Fast.cons (a := r) root (Fast.nil _ _ Data.atom) (Bound.const _ 0)
  refine steps.iterate bound tree state (one.pair (Fast.nil _ _ edge)) ?_
  let ix (j : Steps n) := j.1
  let cur (j : Steps n) := state j.1 j.2.val
  have arg := Fast.id (fun j : Steps n => src j.1)
    (fun j => Data.pair (x j.1) (tree (cur j)))
  have vs : Bound (fun j : Steps n => src j.1) (fun j => (cur j).vertices.length) :=
    (bound.pull ix).mono (fun j => Nat.le_trans (grow_length _ _ _).1 j.2.isLt)
  have es : Bound (fun j : Steps n => src j.1) (fun j => (cur j).edges.length) :=
    (bound.pull ix).mono (fun j => Nat.le_trans (grow_length _ _ _).2 (Nat.le_of_lt j.2.isLt))
  have inc := (arg.fst.comp (g.pull ix)).seedStep
    (inst := fun j : Steps n => inst j.1) arg.snd vs es
  exact inc.congr (fun _ => congrArg tree (grow_succ _ _ _).symm)

namespace Instance

def seed (i : Instance) := initial i.G i.k

theorem root_bound : Bound input (fun i => (otherRoots i.G.n).length) :=
  nBound.mono (by simp [otherRoots])

theorem roots : Fast input data (fun i => row Data.atom (otherRoots i.G.n)) := by
  let ns (i : Instance) := List.range (i.G.n-1)
  have len : Bound input (fun i => (ns i).length) := nBound.mono (by simp [ns])
  have n := header.fst.sub (Fast.const _ _ 1) nBound
  have list := n.range (nBound.mono (fun _ => Nat.sub_le _ _))
  refine list.map len Data.atom (fun _ => Nat.succ) ?_
  have arg := Fast.id (fun j : Slots ns => j.1.input)
    (fun j => .pair j.1.data (.atom (item ns j)))
  exact arg.snd.succ ((nBound.pull (fun j : Slots ns => j.1)).mono (by
    intro j
    have h : item ns j < j.1.G.n-1 := List.mem_range.mp (item_mem ns j)
    omega))

theorem from_root (i : Instance) {r : Nat} (hr : r < i.G.n) :
    Feasible i.G i.k (fromRoot i.G i.k r).1 := by
  obtain ⟨s,hs⟩ := i.conn
  exact (root_spec (t := s) i.pos hs.tree (hs.spans hr) (by rw [hs.quota];exact i.cap)).1

theorem seed_fast : Fast input data (fun i => tree i.seed) := by
  let rs (i : Instance) := otherRoots i.G.n
  let f (i : Instance) (r : Nat) := (fromRoot i.G i.k r).1
  have first : Fast input data (fun i => tree (f i 0)) :=
    graph_data.grow (inst := _root_.id) quota (Fast.const _ _ 0)
  have rest := roots.map root_bound tree f (by
    let ix (j : Slots rs) := j.1
    have arg := Fast.id (fun j : Slots rs => j.1.input)
      (fun j => .pair j.1.data (.atom (item rs j)))
    exact (arg.fst.comp (graph_data.pull ix)).grow (inst := ix)
      (arg.fst.comp (quota.pull ix)) arg.snd)
  refine first.cheapest (inst := _root_.id) rest (root_bound.mono (by simp)) ?_
  intro i u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact from_root i (Nat.lt_of_lt_of_le i.pos i.cap)
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hr
  have small := List.mem_range.mp hn
  apply from_root i
  omega

theorem seed_valid (i : Instance) : Feasible i.G i.k i.seed :=
  Seed.feasible i.conn i.pos i.cap

theorem seed_program (base : ∀ xs, FitsBase (wordSize 1 xs) xs) :
    ∃ (p : Program) (c K e : Nat), 0 < c ∧ p.IsDeterministic ∧
      ∀ i : Instance, ∀ ω, ∃ k ≤ Driver.envelope K e (bits i.input),
        RunsTo (wordSize c i.input) p i.input ω i.seed.encode k ∧
        Feasible i.G i.k i.seed ∧
        ∀ t, Feasible i.G i.k t → i.seed.cost ≤ ((i.k-1 : Nat) : Rat)*t.cost := by
  have h := seed_fast.writeTree seed_valid (fun _ => rfl) (nBound.mono cap)
  have len : Bound input (fun i => i.seed.encode.length) := by
    refine ((Bound.const _ 5).mul (nBound.mono cap)).mono ?_
    intro i
    have := encoded_tree (seed_valid i)
    omega
  obtain ⟨p,c,K,e,hc,det,go⟩ := general_run (src := input)
    (dst := fun i => i.seed.encode) base h len
  refine ⟨p,c,K,e,hc,det,?_⟩
  intro i ω
  obtain ⟨k,hk,r⟩ := go i ω
  exact ⟨k,hk,r,seed_valid i,fun _ ht => Seed.bound i.pos ht⟩

end Instance
theorem seed_cases (base : ∀ xs, FitsBase (wordSize 1 xs) xs) :
    ∃ (p : Program) (c K e : Nat), 0 < c ∧ p.IsDeterministic ∧
      ∀ G k, Connected G → 0 < k → k ≤ G.n →
        (k ≤ 2 ∨ ∃ t, Feasible G k t ∧ t.cost = 0) → Machine.Solves p c K e G k := by
  obtain ⟨p,c,K,e,hc,det,go⟩ := Instance.seed_program base
  refine ⟨p,c,K,e,hc,det,?_⟩
  intro G k conn pos cap cases ω
  let i : Instance := ⟨G,k,conn,pos,cap⟩
  obtain ⟨t,b,r,valid,cost⟩ := go i ω
  refine ⟨i.seed,t,r,b,valid,?_⟩
  intro u hu
  rcases cases with small|⟨s,hs,hz⟩
  · have le : ((k-1 : Nat) : Rat) ≤ target :=
      Rat.le_trans (Rat.natCast_le_natCast.mpr (show k-1 ≤ 1 by omega))
        target_ge
    exact Rat.le_trans (cost u hu) (Rat.mul_le_mul_of_nonneg_right le u.nonneg)
  · have free : i.seed.cost = 0 := Seed.zero pos hs hz
    rw [free]
    exact Rat.mul_nonneg target_nn u.nonneg

end KMST.RAM
