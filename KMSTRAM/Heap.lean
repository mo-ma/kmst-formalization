import KMSTRAM.Run

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Immutable pairs use two consecutive memory words. Registers contain
raw atoms or addresses according to the type of the stored data. Register
zero is the first free address. Lower positive registers are reserved
for callers. -/
namespace KMST.RAM
open WordRAM
set_option autoImplicit false

inductive Data where
  | atom (x : Nat)
  | pair (a b : Data)
  deriving Repr, DecidableEq

def Stores (s : State) : Nat → Data → Prop
  | ptr,.atom x => ptr = x
  | ptr,.pair a b => ptr+1 < s.regs 0 ∧
      Stores s (s.mem ptr) a ∧ Stores s (s.mem (ptr+1)) b

def Holds (s : State) (j : Nat) (x : Data) := Stores s (s.regs j) x

structure Frame (j : Nat) (s t : State) (a : Nat) : Prop where
  grows : s.regs 0 ≤ t.regs 0
  size : t.regs 0 ≤ s.regs 0 + a
  mem : ∀ x, x < s.regs 0 → t.mem x = s.mem x
  regs : ∀ i, 0 < i → i < j → t.regs i = s.regs i

variable {s t u : State} {a b i j k p w : Nat} {x y z : Data}

theorem Frame.refl (j : Nat) (s : State) : Frame j s s 0 :=
  ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ => rfl,fun _ _ _ => rfl⟩

theorem Frame.mono (h : Frame k s t a) (reg : j ≤ k) (cap : a ≤ b) : Frame j s t b :=
  ⟨h.grows,Nat.le_trans h.size (Nat.add_le_add_left cap _),h.mem,
    fun _ p hlt => h.regs _ p (Nat.lt_of_lt_of_le hlt reg)⟩

theorem Frame.trans (h : Frame j s t a) (g : Frame j t u b) : Frame j s u (a+b) := by
  refine ⟨Nat.le_trans h.grows g.grows,?_,?_,fun i p l => (g.regs i p l).trans (h.regs i p l)⟩
  · have := g.size;have := h.size;omega
  intro x hx
  exact (g.mem _ (Nat.lt_of_lt_of_le hx h.grows)).trans (h.mem _ hx)

theorem Frame.save (s : State) (pos : 0 < j) (v : Nat) : Frame j s (setR s j v) 0 := by
  have eq : (setR s j v).regs 0 = s.regs 0 := Function.update_of_ne (by omega : 0 ≠ j) _ _
  refine ⟨by rw [eq];omega,by rw [eq];omega,fun _ _ => rfl,?_⟩
  intro i _ hi
  exact Function.update_of_ne (show i ≠ j by omega) _ _

theorem Frame.keep (h : Frame k s t a) (old : Stores s p x) : Stores t p x := by
  induction x generalizing p with
  | atom => exact old
  | pair x y ih ig =>
    obtain ⟨room,left,right⟩ := old
    rw [Stores,h.mem p (by omega),h.mem (p+1) room]
    exact ⟨Nat.lt_of_lt_of_le room h.grows,ih left,ig right⟩

theorem Frame.holds (h : Frame k s t a) (pos : 0 < j) (le : j < k) (old : Holds s j x) :
    Holds t j x := by
  rw [Holds,h.regs j pos le];exact h.keep old

structure Code where
  stmt : Nat → Stmt
  det : ∀ j, (stmt j).NoRand

def Computes (w : Nat) (c : Code) (x y : Data) (b : Nat) :=
  ∀ (j : Nat), 0 < j → ∀ s : State, s.regs 0 + b < 2^w → Holds s j x →
    ∃ t, Run w (c.stmt j) s t b ∧ Frame j s t b ∧ Holds t j y

variable {c d : Code}

theorem Computes.mono (h : Computes w c x y a) (le : a ≤ b) : Computes w c x y b := by
  intro j pos s room val
  obtain ⟨t,run,frame,out⟩ := h j pos s (by omega) val
  exact ⟨t,run.mono le,frame.mono (Nat.le_refl _) le,out⟩

def Code.id : Code := ⟨fun _ => .nop,fun _ => trivial⟩

theorem pass (w : Nat) (x : Data) : Computes w Code.id x x 1 :=
  fun j _ s _ h => ⟨s,Run.nop w s,(Frame.refl j s).mono (Nat.le_refl _) (by decide),h⟩

def Code.comp (c d : Code) : Code :=
  ⟨fun i => .seq (c.stmt i) (d.stmt i),fun i => ⟨c.det i,d.det i⟩⟩

theorem Computes.comp (h : Computes w c x y a) (g : Computes w d y z b) :
    Computes w (c.comp d) x z (a+b+1) := by
  intro j pos s room val
  obtain ⟨t,r1,f1,out⟩ := h j pos s (by omega) val
  obtain ⟨u,r2,f2,res⟩ := g j pos t (by have := f1.size;omega) out
  exact ⟨_,r1.seq r2,(f1.trans f2).mono (Nat.le_refl _) (Nat.le_succ _),res⟩

end KMST.RAM
