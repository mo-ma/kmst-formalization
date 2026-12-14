import KMST.Steiner.Revenue

namespace KMST.Steiner
set_option autoImplicit false

open Growth
local instance : Tuning := numerical

variable {G : Graph} {e : Wire} {p q : List Wire} {r : Request}
  {A B C : Net} {X : List Nat} {u v w d : Nat}

def Same (p : List Wire) (z : Nat → Bool) :=
  ∀ e ∈ p, z e.1 = z e.2

def Joins (p : List Wire) (u v : Nat) :=
  ∀ z, Same p z → z u = z v

def Valid (G : Graph) (X : List Nat) (r : Request) :=
  r.link ∈ pairs X ∧ r.path ⊆ wires G ∧ Joins r.path r.link.1 r.link.2

def Good (G : Graph) (X : List Nat) (A : Net) := ∀ r ∈ A, Valid G X r

def Covers (X : List Nat) (A : Net) :=
  ∀ z, Same (A.map Request.link) z → ∀ u ∈ X, ∀ v ∈ X, z u = z v

def expand (G : Graph) (p : List Wire) := p.flatMap fun e => Metric.path G e.1 e.2

def used (G : Graph) (A : Net) := (wires G).filter (fun e => 0 < load A e)

def extract (G : Graph) (u : Nat) (A : Net) := Test.connect u (expand G (used G A))

theorem Same.sub {z : Nat → Bool} (h : Same p z) (inc : q ⊆ p) : Same q z :=
  fun _ he => h _ (inc he)

theorem Joins.more (h : Joins p u v) (inc : p ⊆ q) : Joins q u v :=
  fun _ same => h _ (same.sub inc)

theorem expansion (conn : Connected G) (ok : p ⊆ wires G) :
    expand G p ⊆ G.oriented ∧
    (∀ z : Nat → Bool, (∀ e ∈ expand G p, z e.u = z e.v) → Same p z) ∧
    total Edge.weight (expand G p) = total (lengthOf G) p := by
  refine ⟨?_,?_,Test.sum_routes _ _⟩
  · intro a ha
    obtain ⟨e,he,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨hu,hv⟩ := mem_wires.mp (ok he)
    exact (Metric.shortest conn hu hv).1.input ha
  · intro z h e he
    obtain ⟨hu,hv⟩ := mem_wires.mp (ok he)
    exact (Metric.shortest conn hu hv).1.agree z
      (fun a ha => h _ (List.mem_flatMap.mpr ⟨e,he,ha⟩))

theorem shortcut (conn : Connected G) (hu : u < G.n) (ok : p ⊆ wires G) (h : Joins p u v) :
    lengthOf G (u,v) ≤ total (lengthOf G) p := by
  obtain ⟨sub,agree,eq⟩ := expansion conn ok
  rw [← eq]
  apply Test.route_price conn hu sub
  intro z diff
  apply Classical.byContradiction
  intro no
  exact diff (h _ (agree z (fun e he => Classical.byContradiction (fun ne => no ⟨_,he,ne⟩))))

theorem total_filter {α : Type} (pred : α → Bool) (f : α → Rat) (l : List α) :
    total f (l.filter pred) = total (fun x => if pred x then f x else 0) l := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.filter_cons,total]
    split <;> simp only [total,ih,Rat.zero_add]

theorem extract_spec (conn : Connected G) (hu : u < G.n) (root : u ∈ X)
    (good : Good G X A) (cover : Covers X A) :
    let t := extract G u A
    Builds G t.vertices t.edges ∧ X ⊆ t.vertices ∧ t.cost ≤ rent G A := by
  obtain ⟨sub,agree,eq⟩ := expansion conn (show used G A ⊆ wires G from List.filter_sublist.subset)
  have span : Metric.Spans [u] (expand G (used G A)) X := by
    intro z start closed v hv
    have same : Same (A.map Request.link) z := by
      intro a ha
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ha
      obtain ⟨_,path,joins⟩ := good r hr
      exact joins _ (fun e he => agree z closed _ (List.mem_filter.mpr
        ⟨path he,decide_eq_true (load_pos.mpr ⟨r,hr,he⟩)⟩))
    exact (cover z same v hv u root).trans (start u List.mem_cons_self)
  obtain ⟨b,inc,cost⟩ := Test.connect_spec hu sub span
  rw [eq,used,total_filter] at cost
  exact ⟨b,inc,by simpa only [decide_eq_true_eq,rent] using cost⟩

end KMST.Steiner
