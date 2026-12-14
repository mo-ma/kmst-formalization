import KMST.Test.Lists
import KMST.Metric.Paths
import KMST.Metric.Restore

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth

variable {G : Graph} {vs : List Nat} {es : List Edge} {u v : Nat}

theorem diameter (conn : Connected G) (b : Builds G vs es) (hu : u ∈ vs) (hv : v ∈ vs) :
    Metric.distance G u v ≤ total Edge.weight es := by
  have aux (g : Nat → Nat → Rat) (zero : ∀ x, g x x = 0)
      (left : ∀ e ∈ G.oriented, ∀ x, g e.v x ≤ e.weight + g e.u x)
      (right : ∀ e ∈ G.oriented, ∀ x, g x e.v ≤ e.weight + g x e.u) :
      g u v ≤ total Edge.weight es := by
    induction b generalizing u v with
    | start =>
      simp only [List.mem_singleton] at hu hv
      rw [hu,hv,zero,total];exact Rat.le_refl
    | @attach ws fs e prev he old fresh ih =>
      rw [total]
      have nn := e.nonneg
      rcases List.mem_cons.mp hu with rfl|a <;> rcases List.mem_cons.mp hv with rfl|c
      · have hn : 0 ≤ total Edge.weight fs := Tree.nonneg ⟨[],fs⟩
        rw [zero];grind
      · have := left e he v;have := ih old c;grind
      · have := right e he u;have := ih a old;grind
      · have := ih a c;grind
  let D := Metric.distances G conn
  have symm (x y : Nat) : D.dist x y = D.dist y x := by
    by_cases hx : x < G.n
    · by_cases hy : y < G.n
      · simp only [D,Metric.distances,hx,hy,and_self,if_true]; exact Metric.symmetry conn hx hy
      · simp [D,Metric.distances,hy]
    · simp [D,Metric.distances,hx]
  have bound : D.dist u v ≤ total Edge.weight es := by
    apply aux D.dist D.self D.step
    intro e he x
    rw [symm x e.v,symm x e.u]
    exact D.step e he x
  simpa only [D,Metric.distances,b.valid _ hu,b.valid _ hv,and_self,if_true] using bound

def paths (G : Graph) :=
  (List.range G.n).flatMap fun u => (List.range G.n).map (Metric.path G u)

theorem paths_size (G : Graph) : (paths G).length = G.n * G.n := by
  have aux (us : List Nat) :
      (us.flatMap fun u => (List.range G.n).map (Metric.path G u)).length = us.length * G.n := by
    induction us with
    | nil => simp
    | cons u us ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_map,List.length_range,List.length_cons,ih,Nat.succ_mul]
      omega
  rw [paths,aux,List.length_range]

theorem paths_valid (conn : Connected G) (h : es ∈ paths G) : es ⊆ G.oriented := by
  obtain ⟨u,hu,mem⟩ := List.mem_flatMap.mp h
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
  exact (Metric.shortest conn (List.mem_range.mp hu) (List.mem_range.mp hv)).1.input

def pathChoices (G : Graph) (m : Nat) := words (paths G) (2*m)

theorem pathChoices_size (G : Graph) (m : Nat) :
    (pathChoices G m).length ≤ (G.n*G.n+1)^(2*m) := by
  simpa only [paths_size] using words_size (paths G) (2*m)

end KMST.Test
