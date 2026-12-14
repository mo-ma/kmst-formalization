import KMST.Steiner.Comparison

namespace KMST.Steiner
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable {G : Graph} {X : List Nat} {A B C : Net} {u v H t : Nat} {r : Request}

/-- Partition by the new toll. The two filters make the RAM implementation direct. -/
def place (f : Request → Rat) (r : Request) (A : Net) : Net :=
  let l := fun s => decide (f s ≤ f r)
  A.filter l ++ r :: A.filter (fun s => !(l s))

def arrange (f : Request → Rat) : Net → Net
  | [] => []
  | r :: A => place f r (arrange f A)

theorem place_perm (f : Request → Rat) (r : Request) (A : Net) :
    (place f r A).Perm (r :: A) :=
  List.perm_middle.trans ((List.filter_append_perm _ _).cons r)

theorem arrange_perm (f : Request → Rat) (A : Net) : (arrange f A).Perm A := by
  induction A with
  | nil => exact .refl _
  | cons r A ih => exact (place_perm _ _ _).trans (ih.cons r)

theorem arrange_ordered (f : Request → Rat) (A : Net) : Ordered f (arrange f A) := by
  induction A with
  | nil => exact List.Pairwise.nil
  | cons r A ih =>
    unfold Ordered at *
    have upper (s : Request) (hs : s ∈ (arrange f A).filter (fun x => !decide (f x ≤ f r))) :
        f r ≤ f s := by simp at hs;grind
    rw [arrange,place]
    refine List.pairwise_append.mpr ⟨ih.filter _,List.pairwise_cons.mpr ⟨upper,ih.filter _⟩,?_⟩
    intro s hs b hb
    have low := of_decide_eq_true (List.mem_filter.mp hs).2
    rcases List.mem_cons.mp hb with rfl|hb
    · exact low
    · exact Rat.le_trans low (upper _ hb)

def reprice (G : Graph) (A : Net) := arrange (toll G A) A

theorem reprice_perm (G : Graph) (A : Net) : (reprice G A).Perm A := arrange_perm _ _

theorem load_perm (h : A.Perm B) : load A = load B :=
  funext (fun _ => h.countP_eq _)

theorem reprice_ordered (G : Graph) (A : Net) :
    Ordered (toll G (reprice G A)) (reprice G A) := by
  have eq : toll G (reprice G A) = toll G A := by unfold toll;rw [load_perm (reprice_perm G A)]
  rw [eq]
  exact arrange_ordered _ _

theorem reprice_phi (G : Graph) (A : Net) : phi G (reprice G A) = phi G A := by
  unfold phi
  rw [load_perm (reprice_perm G A)]

def update (A B : Net) := B ++ keep (B.map Request.link) A

theorem update_cover (cov : Covers X A) (B : Net) : Covers X (update A B) := by
  intro z hz
  rw [update,List.map_append,same_append] at hz
  exact cov z (preserved hz.1 hz.2)

theorem update_bill (G : Graph) (A B : Net) :
    phi G (update A B) + saving (toll G A) A B ≤ phi G B + phi G A := by
  obtain ⟨C,perm,pay⟩ := bill (toll G A) (B.map Request.link) A
  rw [saving,← pay]
  exact drop_gain B perm

end KMST.Steiner
