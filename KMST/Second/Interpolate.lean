import KMST.Second.Prefix

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Discharge the second search with a single purchase. The purchased
tree and the parcel links remain fixed while the price changes. Only
first-hit credits and their order are recomputed at a new threshold. -/
namespace KMST.Second
open Growth Purchase First Param Search

def answer (solve : Solver) (i : Input) (k : Nat) (B : Rat) (H : Tree) (z : Rat) :
    Action → Tree
  | .switch => change solve (point i (line i.price B) z) B H k
  | .direct b x y =>
    let p := line i.price B
    let j := pick i (boughtGraph i B H) b
    let t := Bridge.transition (point j p z) (point j p x) (point j p y) k
    if b then Purchase.restore (point i p z) (pieces i B H) t k else orderTree t i.root

def second (solve : Solver) (i : Input) (k : Nat) (B : Rat) (H : Tree) : Tree :=
  let j := boughtGraph i B H
  let r := bracket i j B k
  let z := boundary i j B k r
  answer solve i k B H z (action i j B k r z)

variable {i : Input} {k : Nat} {B mu x y z : Rat} {O H : Tree} {p : Form} {solve : Solver}

theorem pieces_at (i : Input) (B : Rat) (H : Tree) (p : Form) (z : Rat) :
    pieces (point i p z) B H = pieces i B H := by
  have eq (bs : List Part) (seen : List Nat) :
      assign (point i p z) (rho explicit B) seen bs = assign i (rho explicit B) seen bs := by
    induction bs generalizing seen with
    | nil => rfl
    | cons a bs ih =>
      rw [assign,assign,ih];rfl
  exact eq _ _

theorem bought_at (i : Input) (B : Rat) (H : Tree) (p : Form) (z : Rat) :
    point (boughtGraph i B H) p z = boughtGraph (point i p z) B H := by
  unfold boughtGraph;rw [pieces_at];rfl

theorem again (h : Bought i k B mu O H) (p : Form) (z : Rat) :
    Bought (point i p z) k B mu O H :=
  ⟨h.ready,h.complete,h.guess,h.pos,h.tree,h.nn,h.start,h.comparison⟩

theorem setup (h : Bought i k B i.price O H) (cap : i.price ≤ upper B)
    (small : size (boughtGraph i B H) < k) :
    Setup i (boughtGraph i B H) B O.cost k :=
  ⟨rfl,h.ready.connected,connected h.ready.connected _ _ _,h.valid,h.valid,h.ready.short,
    Purchase.short h.ready.short _ _ _,h.guess,h.pos,h.ready.capacity,cap,rfl,h.start,small⟩

theorem full_case (h : Bought i k B mu O H) (order : mu ≤ i.price)
    (enough : threshold explicit B ≤ First.value i k) {t : Tree}
    (tree : Unordered (boughtGraph i B H).G t) (keep : i.fixed ⊆ t.vertices)
    (num : k ≤ t.vertices.length)
    (cost : SizeCost (First.value (boughtGraph i B H) k) (rho explicit B) t.cost) :
    Good i k O.cost (Purchase.restore i (pieces i B H) t k) := by
  have ctrl : Controlled i.G (boughtGraph i B H).G (pieces i B H) := by
    have := control i (pieces i B H) [] 0
    rw [List.append_nil] at this;exact this
  exact h.recover h.linked ctrl tree (keep List.mem_cons_self) num (h.full order enough) cost

theorem old_case (h : Bought i k B mu O H) (low : First.value i k ≤ threshold explicit B)
    {t : Tree} (tree : Unordered i.G t) (keep : i.fixed ⊆ t.vertices) (num : t.vertices.length = k)
    (cost : SizeCost (First.value i k) (rho explicit B) t.cost) :
    Good i k O.cost (orderTree t i.root) := by
  obtain ⟨ok,eq,_⟩ := tree.order (keep List.mem_cons_self)
  rw [num] at ok
  exact ⟨ok,.fromRun h.guess (.empty low rfl rfl) cost (by rw [eq,Rat.add_zero];exact Rat.le_refl)⟩

theorem answer_spec (solver : Moves solve) (h : Bought i k B i.price O H)
    (cap : i.price ≤ upper B) (nn : 0 ≤ z) {a : Action}
    (ok : Correct i (boughtGraph i B H) B k z a) :
    Good i k O.cost (answer solve i k B H z a) := by
  let p := line i.price B
  let u := point i p z
  let j := boughtGraph i B H
  have later := again h p z
  have higher : i.price ≤ u.price := by
    have le : i.price ≤ p.eval z := line_ge cap nn
    rw [show u.price = p.eval z from price i (Rat.le_trans i.priceNonneg le)]
    exact le
  cases a with
  | switch =>
    obtain ⟨atT,gap⟩ := ok
    rw [bought_at] at gap
    exact change_spec solver later higher atT gap
  | direct b x y =>
    obtain ⟨allowed,l,r,lo,hi⟩ := ok
    cases b with
    | false =>
      have sol := Bridge.transition_spec l r h.ready.connected h.valid h.ready.short lo hi
      exact old_case later (by simpa only [allows,Bool.false_eq_true,if_false] using allowed)
        sol.1 sol.2.1 sol.2.2.1 sol.2.2.2
    | true =>
      have conn : Connected j.G := connected h.ready.connected _ _ _
      have short : Short j (rho explicit B) := Purchase.short h.ready.short _ _ _
      obtain ⟨tree,keep,num,cost⟩ := Bridge.transition_spec l r conn h.valid short lo hi
      let t := Bridge.transition (point j p z) (point j p x) (point j p y) k
      have tc : SizeCost (First.value (boughtGraph u B H) k) (rho explicit B) t.cost := by
        have same : point j p z = boughtGraph u B H := bought_at _ _ _ _ _
        rw [← same];exact cost
      have tg : Unordered (boughtGraph u B H).G t := by
        rw [show boughtGraph u B H = point j p z from (bought_at _ _ _ _ _).symm]
        exact tree
      change Good i k O.cost (Purchase.restore u (pieces i B H) t k)
      rw [← pieces_at i B H p z]
      exact full_case later higher (by simpa only [allows,if_true] using allowed)
        tg keep (Nat.le_of_eq num.symm) tc

theorem second_spec (solver : Moves solve) (h : Bought i k B i.price O H)
    (cap : i.price ≤ upper B) (small : size (boughtGraph i B H) < k) :
    Good i k O.cost (second solve i k B H) := by
  have loc := resolve (setup h cap small)
  exact answer_spec solver h cap loc.nn (action_spec loc)

end KMST.Second
