import KMST.Metric.Walk
import KMST.Growth.Net

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A bounded-edge shortest-path table. An absent entry denotes no
walk within the current edge budget. At each round, each source scans
both orientations of every input edge against the previous table.
All returned routes are actual input edges. -/
namespace KMST.Metric

abbrev Path := List Edge
abbrev Table := List (Option Path)
def value (p : Path) := total Edge.weight p

def best : List Path → Option Path
  | [] => none
  | a :: xs => match best xs with
    | none => some a
    | some b => if value a ≤ value b then some a else some b

theorem best_spec (xs : List Path) :
    match best xs with
    | none => xs = []
    | some a => a ∈ xs ∧ ∀ x ∈ xs, value a ≤ value x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [best]
    cases hb : best xs with
    | none =>
      rw [hb] at ih
      change xs = [] at ih
      subst xs
      simp
    | some b =>
      rw [hb] at ih
      by_cases h : value a ≤ value b <;> simp [h] at ih ⊢ <;> grind

theorem best_le {xs : List Path} {f : Path} (hf : f ∈ xs) :
    ∃ p, best xs = some p ∧ value p ≤ value f := by
  have := best_spec xs
  cases eq : best xs with
  | none =>
    rw [eq] at this
    change xs = [] at this
    rw [this] at hf; contradiction
  | some p =>
    rw [eq] at this
    exact ⟨p,rfl,this.2 _ hf⟩

def lookup (row : Table) (u : Nat) := row.getD u none
def tabulate (n : Nat) (f : Nat → Option Path) := (List.range n).map f

theorem read_tab {n u : Nat} (hu : u < n) (f : Nat → Option Path) :
    lookup (tabulate n f) u = f u := by
  have h : u < (List.range n).length := by simpa using hu
  rw [lookup,tabulate,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_eq_getElem h,List.getElem_range]
  rfl

def direct (u v : Nat) : Option Path := if u = v then some [] else none

def via (row : Table) (u : Nat) (e : Edge) : Option Path :=
  if e.u = u then (lookup row e.v).map (e :: ·) else none

def candidates (G : Graph) (v : Nat) (row : Table) (u : Nat) :=
  (direct u v).toList ++ G.oriented.filterMap (via row u)

def table (G : Graph) (v : Nat) : Nat → Table
  | 0 => tabulate G.n (fun u => direct u v)
  | n+1 =>
    let prev := table G v n
    tabulate G.n (fun u => best (candidates G v prev u))

def Sound (G : Graph) (v n : Nat) (row : Table) :=
  ∀ u < G.n, ∀ p, lookup row u = some p → Walk G u v p ∧ p.length ≤ n

def Complete (G : Graph) (v n : Nat) (row : Table) :=
  ∀ u < G.n, ∀ p, Walk G u v p → p.length ≤ n →
    ∃ q, lookup row u = some q ∧ value q ≤ value p

variable {G : Graph} {u v n : Nat} {row : Table} {p : Path}

theorem candidate_sound (h : Sound G v n row) (mem : p ∈ candidates G v row u) :
    Walk G u v p ∧ p.length ≤ n+1 := by
  rcases List.mem_append.mp mem with hp | hp
  · by_cases eq : u = v
    · subst u
      have ep : p = [] := by simpa [direct] using hp
      subst p
      exact ⟨.stay _,by simp⟩
    · simp [direct,eq] at hp
  · obtain ⟨e,he,ev⟩ := List.mem_filterMap.mp hp
    unfold via at ev
    split at ev
    · next eq =>
      subst u
      cases hx : lookup row e.v with
      | none => simp [hx] at ev
      | some q =>
        have ep : e :: q = p := by simpa [hx] using ev
        subst p
        obtain ⟨walk,len⟩ := h _ (Graph.oriented_bounds he).2 q hx
        exact ⟨.step he walk,Nat.succ_le_succ len⟩
    · contradiction

theorem candidate_complete (h : Complete G v n row) (walk : Walk G u v p)
    (len : p.length ≤ n+1) :
    ∃ q ∈ candidates G v row u, value q ≤ value p := by
  cases walk with
  | stay =>
    exact ⟨[],List.mem_append_left _ (by simp [direct]), Rat.le_refl⟩
  | @step e _ es he tail =>
    rw [List.length_cons] at len
    obtain ⟨q,hq,cheap⟩ := h _ (Graph.oriented_bounds he).2 es tail (by omega)
    refine ⟨e :: q,List.mem_append_right _ (List.mem_filterMap.mpr
      ⟨e,he,by simp [via,hq]⟩),?_⟩
    unfold value at *
    rw [total,total]
    grind

theorem table_spec (G : Graph) (v n : Nat) :
    Sound G v n (table G v n) ∧ Complete G v n (table G v n) := by
  induction n with
  | zero =>
    constructor
    · intro u hu p hp
      rw [table,read_tab hu,direct] at hp
      split at hp
      · next eq => subst u; cases hp; exact ⟨.stay _,Nat.le_refl _⟩
      · contradiction
    · intro u hu p walk len
      cases walk with
      | stay => exact ⟨[],by rw [table,read_tab hu]; simp [direct],Rat.le_refl⟩
      | step => simp at len
  | succ n ih =>
    constructor
    · intro u hu p hp
      rw [table,read_tab hu] at hp
      have spec := best_spec (candidates G v (table G v n) u)
      rw [hp] at spec
      exact candidate_sound ih.1 spec.1
    · intro u hu p walk len
      rw [table,read_tab hu]
      obtain ⟨q,hq,le⟩ := candidate_complete ih.2 walk len
      obtain ⟨r,hr,bound⟩ := best_le hq
      exact ⟨r,hr,Rat.le_trans bound le⟩

def path (G : Graph) (u v : Nat) : Path := (lookup (table G v (G.n-1)) u).getD []
def distance (G : Graph) (u v : Nat) := value (path G u v)

theorem shortest (conn : Connected G) (hu : u < G.n) (hv : v < G.n) :
    Walk G u v (path G u v) ∧ (path G u v).length ≤ G.n-1 ∧
      ∀ p, Walk G u v p → distance G u v ≤ total Edge.weight p := by
  obtain ⟨sound,complete⟩ := table_spec G v (G.n-1)
  obtain ⟨q,hq⟩ := conn.walk hu hv
  obtain ⟨r,hr,short,_⟩ := hq.shorten hv
  obtain ⟨s,hs,_⟩ := complete u hu r hr short
  have ep : path G u v = s := by rw [path,hs]; rfl
  obtain ⟨hw,hl⟩ := sound u hu s hs
  refine ⟨by rw [ep]; exact hw,by rw [ep]; exact hl,?_⟩
  intro p hp
  obtain ⟨p',h',size',le⟩ := hp.shorten hv
  obtain ⟨q',eq,le'⟩ := complete u hu p' h' size'
  rw [hs] at eq
  cases eq
  rw [distance,ep]
  exact Rat.le_trans le' le

theorem nonneg (G : Graph) (u v : Nat) : 0 ≤ distance G u v :=
  Tree.nonneg ⟨[],path G u v⟩

theorem symmetry (conn : Connected G) (hu : u < G.n) (hv : v < G.n) :
    distance G u v = distance G v u := by
  have oneWay {x y : Nat} (hx : x < G.n) (hy : y < G.n) :
      distance G x y ≤ distance G y x := by
    obtain ⟨q,hq,cost⟩ := (shortest conn hy hx).1.reverse
    have le := (shortest conn hx hy).2.2 q hq
    rw [cost] at le
    exact le
  exact Rat.le_antisymm (oneWay hu hv) (oneWay hv hu)

theorem triangle {w : Nat} (conn : Connected G) (hu : u < G.n)
    (hv : v < G.n) (hw : w < G.n) :
    distance G u w ≤ distance G u v + distance G v w := by
  have goal := (shortest conn hu hw).2.2 _
    ((shortest conn hu hv).1.append (shortest conn hv hw).1)
  rw [total_append] at goal
  exact goal

def distances (G : Graph) (conn : Connected G) : Growth.Distances G where
  dist x y := if x < G.n ∧ y < G.n then distance G x y else 0
  self := by
    intro v
    split
    · next h =>
      exact Rat.le_antisymm ((shortest conn h.1 h.1).2.2 _ (.stay _)) (nonneg G v v)
    · rfl
  nonneg := by intro x y; split; exact nonneg _ _ _; exact Rat.le_refl
  step := by
    intro e he x
    obtain ⟨hu,hv⟩ := Graph.oriented_bounds he
    by_cases hx : x < G.n
    · rw [if_pos ⟨hv,hx⟩,if_pos ⟨hu,hx⟩]
      have le := (shortest conn hv hx).2.2 _
        (Walk.step (Graph.flip_mem he) (shortest conn hu hx).1)
      exact le
    · simp [hx,Rat.add_zero,e.nonneg]

end KMST.Metric
