import KMST.Steiner.Reprice

namespace KMST.Steiner
open Growth
set_option autoImplicit false
local instance : Tuning := numerical

variable {G : Graph} {X : List Nat} {A B C : Net} {u v H t : Nat} {r : Request}

def requests (G : Graph) (X : List Nat) (H : Nat) : Net :=
  ((pairs X).flatMap (fun e => (Test.words (wires G) (depth H)).map (Request.mk e))).filter
    (fun r => decide (Tied r.path r.link))

def blocks (G : Graph) (X : List Nat) (H : Nat) :=
  Test.words (requests G X H) (width H)

theorem requests_iff : r ∈ requests G X H ↔ Valid G X r ∧ r.path.length ≤ depth H := by
  rw [requests,List.mem_filter,List.mem_flatMap,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨e,he,h⟩,tie⟩
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
    obtain ⟨sub,len⟩ := Test.words_iff.mp hp
    exact ⟨⟨he,sub,tie⟩,len⟩
  · rintro ⟨⟨he,sub,tie⟩,len⟩
    exact ⟨⟨_,he,List.mem_map.mpr ⟨_,Test.words_iff.mpr ⟨sub,len⟩,rfl⟩⟩,tie⟩

theorem blocks_iff : B ∈ blocks G X H ↔ Small G X H B := by
  rw [blocks,Test.words_iff]
  exact ⟨fun h => ⟨h.2,fun _ hr => requests_iff.mp (h.1 hr)⟩,
    fun h => ⟨fun r hr => requests_iff.mpr (h.2 r hr),h.1⟩⟩

def options (G : Graph) (X : List Nat) (A : Net) :=
  A :: (blocks G X levels).map (update A)

def improve (G : Graph) (X : List Nat) (A : Net) :=
  (Test.least (phi G) (options G X A)).getD A

def advance (G : Graph) (X : List Nat) (A : Net) :=
  reprice G (improve G X A)

theorem improve_spec (G : Graph) (X : List Nat) (A : Net) :
    improve G X A ∈ options G X A ∧
    ∀ C ∈ options G X A, phi G (improve G X A) ≤ phi G C := by
  obtain ⟨b,eq,_⟩ := Test.has_least (phi G) (show A ∈ options G X A from List.mem_cons_self)
  rw [improve,eq,Option.getD_some]
  exact Test.least_some eq

theorem progress (G : Graph) (X : List Nat) (A : Net) :
    let δ := phi G A - phi G (advance G X A)
    0 ≤ δ ∧ ∀ B, Small G X levels B → saving (toll G A) A B ≤ phi G B + δ := by
  have best := (improve_spec G X A).2
  dsimp only [advance]
  rw [reprice_phi]
  constructor
  · have := best A List.mem_cons_self
    grind
  · intro B small
    have := best (update A B) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,blocks_iff.mpr small,rfl⟩))
    have := update_bill G A B
    grind

def Bounded (A : Net) := ∀ r ∈ A, r.path.length ≤ depth levels

structure Sound (G : Graph) (X : List Nat) (A : Net) : Prop where
  good : Good G X A
  cov : Covers X A
  short : Bounded A

theorem Sound.permute (h : Sound G X A) (eq : B.Perm A) : Sound G X B :=
  ⟨fun _ hr => h.good _ (eq.subset hr),
   fun z hz => h.cov z (hz.sub (eq.symm.map _).subset), fun _ hr => h.short _ (eq.subset hr)⟩

theorem Sound.advance_ok (h : Sound G X A) :
    Sound G X (advance G X A) ∧ (advance G X A).length ≤ A.length + width levels := by
  have perm := reprice_perm G (improve G X A)
  unfold advance
  rw [perm.length_eq]
  refine And.imp_left (fun ok => Sound.permute ok perm) ?_
  have mem := (improve_spec G X A).1
  rcases List.mem_cons.mp mem with eq | mem
  · rw [eq];exact ⟨h,Nat.le_add_right _ _⟩
  obtain ⟨B,hb,eq⟩ := List.mem_map.mp mem
  rw [← eq]
  obtain ⟨cap,ok⟩ := blocks_iff.mp hb
  obtain ⟨C,p,_⟩ := bill (toll G A) (B.map Request.link) A
  have sub : keep (B.map Request.link) A ⊆ A := (List.subset_append_left _ _).trans p.symm.subset
  refine ⟨⟨?_,update_cover h.cov B,?_⟩,?_⟩
  · intro r hr
    rcases List.mem_append.mp hr with m | m
    · exact (ok _ m).1
    · exact h.good _ (sub m)
  · intro r hr
    rcases List.mem_append.mp hr with m | m
    · exact (ok _ m).2
    · exact h.short _ (sub m)
  · have l := p.length_eq
    rw [List.length_append] at l
    rw [update,List.length_append]
    omega

end KMST.Steiner
