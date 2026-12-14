import KMST.Steiner.Harmonic
import KMST.Test.Steiner

namespace KMST.Steiner
set_option autoImplicit false

open Growth
local instance : Tuning := numerical

abbrev Wire := Nat × Nat

/-- A request joins two terminals by a list of metric edges. -/
structure Request where
  link : Wire
  path : List Wire

abbrev Net := List Request

def pairs (X : List Nat) : List Wire := X.flatMap fun x => X.map fun y => (x,y)

def wires (G : Graph) := pairs (List.range G.n)

def lengthOf (G : Graph) (e : Wire) := Metric.distance G e.1 e.2

def load (A : Net) (e : Wire) := A.countP (fun r => decide (e ∈ r.path))

def phi (G : Graph) (A : Net) :=
  total (fun e => harm (load A e) * lengthOf G e) (wires G)

def toll (G : Graph) (A : Net) (r : Request) :=
  total (fun e => if e ∈ r.path then share (load A e) * lengthOf G e else 0) (wires G)

def rent (G : Graph) (A : Net) :=
  total (fun e => if 0 < load A e then lengthOf G e else 0) (wires G)

variable {G : Graph} {e : Wire} {p q : List Wire} {r : Request}
  {A B C : Net} {X : List Nat} {u v w d : Nat}

theorem mem_pairs : e ∈ pairs X ↔ e.1 ∈ X ∧ e.2 ∈ X := by
  rcases e with ⟨u,v⟩
  simp [pairs]

theorem mem_wires : e ∈ wires G ↔ e.1 < G.n ∧ e.2 < G.n := by
  simp [wires,mem_pairs]

theorem wires_unique (G : Graph) : (wires G).Nodup := by
  let xs := List.range G.n
  have nd : xs.Nodup := List.nodup_range
  suffices ∀ ys : List Nat, ys.Nodup → (ys.flatMap fun x => xs.map fun y => (x,y)).Nodup from
    this _ nd
  intro ys h
  induction ys with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp h
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨nd.map (fun t => (y,t)) (by intro a b ne h;exact ne (Prod.mk.inj h).2),ih tail,?_⟩
    intro a ha b hb he
    subst b
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨z,hz,mem⟩ := List.mem_flatMap.mp hb
    obtain ⟨_,_,eq⟩ := List.mem_map.mp mem
    exact fresh ((Prod.mk.inj eq).1 ▸ hz)

theorem length_nn (G : Graph) (e : Wire) : 0 ≤ lengthOf G e := Metric.nonneg _ _ _

theorem phi_nn (G : Graph) (A : Net) : 0 ≤ phi G A :=
  total_nonneg (fun e _ => Rat.mul_nonneg (harm_nn _) (length_nn G e))

theorem toll_nn (G : Graph) (A : Net) (r : Request) : 0 ≤ toll G A r := by
  apply total_nonneg
  intro e _
  split
  · exact Rat.mul_nonneg (share_nn _) (length_nn G e)
  · exact Rat.le_refl

theorem rent_nn (G : Graph) (A : Net) : 0 ≤ rent G A := by
  apply total_nonneg
  intro e _
  split
  · exact length_nn _ _
  · exact Rat.le_refl

theorem load_append (A B : Net) (e : Wire) : load (A ++ B) e = load A e + load B e :=
  List.countP_append

theorem load_pos : 0 < load A e ↔ ∃ r ∈ A, e ∈ r.path := by
  simp [load,List.countP_pos_iff]

theorem sum_le {α : Type} {f g : α → Rat} {xs : List α}
    (h : ∀ a ∈ xs, f a ≤ g a) : total f xs ≤ total g xs := by
  induction xs with
  | nil => exact Rat.le_refl
  | cons a xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    rw [total,total];have := ih tail;grind

theorem sum_comm {α β : Type} (f : α → β → Rat) (xs : List α) (ys : List β) :
    total (fun a => total (f a) ys) xs = total (fun b => total (fun a => f a b) xs) ys := by
  induction xs with
  | nil =>
    exact (total_zero (fun _ _ => (rfl : total _ [] = (0:Rat)))).symm
  | cons a xs ih =>
    simp only [total,ih,total_add]

theorem phi_add (G : Graph) (A B : Net) : phi G (A ++ B) ≤ phi G A + phi G B := by
  unfold phi
  rw [← total_add]
  refine sum_le ?_
  intro e _
  rw [load_append,← Rat.add_mul]
  exact Rat.mul_le_mul_of_nonneg_right (harm_split _ _) (length_nn _ _)

end KMST.Steiner
