import KMST.Steiner.Promote
import KMST.Steiner.Subadditive

namespace KMST.Steiner
set_option autoImplicit false

open Growth
local instance tuneCluster : Tuning := numerical

variable {G : Graph} {e : Wire} {p q : List Wire} {r : Request}
  {A B C : Net} {X : List Nat} {u v w d : Nat}

def width (H : Nat) := 2 ^ (H+1)
def depth (H : Nat) := 2 * (H+2)

def Small (G : Graph) (X : List Nat) (H : Nat) (A : Net) :=
  A.length ≤ width H ∧ ∀ r ∈ A, Valid G X r ∧ r.path.length ≤ depth H

/-- One unfinished block, completed blocks, and the path that an ancestor
may reuse to reach the exposed terminal. -/
structure Cluster where
  tip : Nat
  trail : List Wire
  active : Net
  done : List Net

def Cluster.links (c : Cluster) := (c.active ++ c.done.flatten).map Request.link

def Cluster.cost (c : Cluster) (G : Graph) (f : Nat → Rat) :=
  total (phi G) c.done + phi G c.active + reserve G f c.active c.trail

structure Fits (G : Graph) (X : List Nat) (H : Nat) (vs : List Nat)
    (u n z k : Nat) (c : Cluster) : Prop where
  terminal : c.tip ∈ X
  trail : c.trail ⊆ wires G
  route : Joins c.trail u c.tip
  valid : Small G X H c.active
  closed : ∀ A ∈ c.done, Small G X H A
  cover : ∀ f, Same c.links f → ∀ v ∈ vs, v ∈ X → f c.tip = f v
  count : c.done.length ≤ n
  size : c.active.length + 1 ≤ 2^z
  short : c.trail.length ≤ k

variable {H z n m k : Nat} {c a b : Cluster} {vs ws : List Nat}

def Cluster.raise (c : Cluster) (u v : Nat) : Cluster := {c with trail := (u,v) :: c.trail}

def Cluster.close (c : Cluster) (u : Nat) : Cluster :=
  ⟨c.tip,[(u,c.tip)],[],c.active :: c.done⟩

theorem Fits.raise (h : Fits G X H vs v n z k c) (hu : u < G.n) (hv : v < G.n) :
    Fits G X H vs u n z (k+1) (c.raise u v) := by
  refine ⟨h.terminal,List.cons_subset.mpr ⟨mem_wires.mpr ⟨hu,hv⟩,h.trail⟩,?_,
    h.valid,h.closed,h.cover,h.count,h.size,Nat.succ_le_succ h.short⟩
  intro f hf
  obtain ⟨l,r⟩ := same_cons.mp hf
  exact l.trans (h.route _ r)

theorem Fits.close (h : Fits G X H vs u n z k c) (hu : u < G.n)
    (valid : X ⊆ List.range G.n) :
    Fits G X H vs u (n+1) 0 1 (c.close u) := by
  refine ⟨h.terminal,List.cons_subset.mpr ⟨mem_wires.mpr ⟨hu,List.mem_range.mp (valid h.terminal)⟩,
    List.nil_subset _⟩,fun f hf => hf _ List.mem_cons_self,by simp [Small,Cluster.close],
    List.forall_mem_cons.mpr ⟨h.valid,h.closed⟩,?_,Nat.succ_le_succ h.count,
    Nat.le_refl _,Nat.le_refl _⟩
  simpa only [Cluster.links,Cluster.close,List.nil_append,List.flatten_cons] using h.cover

theorem raise_bound (G : Graph) (d u v : Nat) (c : Cluster) :
    (c.raise u v).cost G (credit d) ≤ c.cost G (credit d) + credit d 0 * lengthOf G (u,v) := by
  simp only [Cluster.cost,Cluster.raise]
  have := reserve_cons G d c.active c.trail (u,v)
  grind

theorem close_bound (h : Fits G X H vs u n z k c) (conn : Connected G) (hu : u < G.n)
    (d : Nat) :
    (c.close u).cost G (credit (d+1)) ≤ c.cost G (carry 0) := by
  have := reset_price conn hu h.trail h.route d c.active
  simp only [Cluster.cost,Cluster.close,phi_empty,total]
  grind

end KMST.Steiner
