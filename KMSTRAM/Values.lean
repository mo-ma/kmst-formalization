import KMSTRAM.Euclid

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
set_option autoImplicit false

structure Value {ι : Type} (src : ι → List Nat) (x : ι → Data) (n : ι → Nat) : Prop where
  run : Fast src x (fun i => wide (n i))
  size : Bound src (fun i => width (n i))

variable {ι κ : Type} {src : ι → List Nat} {x : ι → Data} {m n : ι → Nat}

namespace Value

theorem pull (a : Value src x m) (f : κ → ι) :
    Value (fun i => src (f i)) (fun i => x (f i)) (fun i => m (f i)) :=
  ⟨a.run.pull f,a.size.pull f⟩

theorem comp {y : ι → Data} (a : Value src y m) (h : Fast src x y) : Value src x m :=
  ⟨h.comp a.run,a.size⟩

theorem congr (a : Value src x m) (eq : ∀ i, m i = n i) : Value src x n :=
  funext eq ▸ a

theorem const (src : ι → List Nat) (x : ι → Data) (a : Nat) : Value src x (fun _ => a) :=
  ⟨Fast.fixed _ _ _,Bound.const _ _⟩

theorem input (h : Fast src x (fun i => .atom (n i))) (mem : ∀ i, n i ∈ src i) :
    Value src x n :=
  ⟨h.widen mem,(Bound.input _).mono (fun i => width_le (word_bound (mem i)))⟩

theorem add (a : Value src x m) (b : Value src x n) : Value src x (fun i => m i+n i) :=
  ⟨a.run.plus b.run a.size b.size,a.size.width_plus b.size⟩

theorem sub (a : Value src x m) (b : Value src x n) : Value src x (fun i => m i-n i) :=
  ⟨a.run.diff b.run a.size b.size,a.size.smaller (fun _ => Nat.sub_le _ _)⟩

theorem mul (a : Value src x m) (b : Value src x n) : Value src x (fun i => m i*n i) :=
  ⟨a.run.times b.run a.size b.size,a.size.width_mul b.size⟩

theorem div (a : Value src x m) (b : Value src x n) (h : ∀ i, 0 < n i) :
    Value src x (fun i => m i/n i) := by
  have v := a.run.divMod b.run a.size b.size h
  unfold qr at v
  exact ⟨v.fst,a.size.smaller (fun _ => Nat.div_le_self _ _)⟩

theorem gcd (a : Value src x m) (b : Value src x n) (h : ∀ i, 0 < n i) :
    Value src x (fun i => (m i).gcd (n i)) :=
  ⟨a.run.gcd b.run a.size b.size,b.size.smaller (fun i =>
    Nat.le_of_dvd (h i) (Nat.gcd_dvd_right _ _))⟩

theorem lt (a : Value src x m) (b : Value src x n) :
    Fast src x (fun i => .atom (if m i < n i then 1 else 0)) :=
  a.run.less b.run a.size b.size

end Value

def signed (z : Int) := Data.pair (wide z.toNat) (wide (-z).toNat)

structure Signed {ι : Type} (src : ι → List Nat) (x : ι → Data) (f : ι → Int) : Prop where
  run : Fast src x (fun i => signed (f i))
  size : Bound src (fun i => width (f i).natAbs)

namespace Signed
variable {f g : ι → Int}

theorem pos (a : Signed src x f) : Value src x (fun i => (f i).toNat) := by
  have h := a.run
  unfold signed at h
  exact ⟨h.fst,a.size.smaller (by intro i;omega)⟩

theorem negPart (a : Signed src x f) : Value src x (fun i => (-f i).toNat) := by
  have h := a.run
  unfold signed at h
  exact ⟨h.snd,a.size.smaller (by intro i;omega)⟩

theorem abs (a : Signed src x f) : Value src x (fun i => (f i).natAbs) :=
  (a.pos.add a.negPart).congr (by intro i;omega)

theorem of_parts (l : Value src x m) (r : Value src x n)
    (eq : ∀ i, f i = (m i : Int) - n i) : Signed src x f := by
  have p : Value src x (fun i => (f i).toNat) :=
    (l.sub r).congr (by intro i;have := eq i;omega)
  have q : Value src x (fun i => (-f i).toNat) :=
    (r.sub l).congr (by intro i;have := eq i;omega)
  exact ⟨p.run.pair q.run,(l.add r).size.smaller (by intro i;have := eq i;omega)⟩

theorem nat (l : Value src x n) : Signed src x (fun i => (n i : Int)) :=
  of_parts l (.const _ _ 0) (by simp)

theorem neg (a : Signed src x f) : Signed src x (fun i => -f i) :=
  of_parts a.negPart a.pos (by intro i;omega)

theorem add (a : Signed src x f) (b : Signed src x g) :
    Signed src x (fun i => f i+g i) :=
  of_parts (a.pos.add b.pos) (a.negPart.add b.negPart) (by intro i;omega)

theorem expand (a b : Int) : a*b =
    ((a.toNat*b.toNat+(-a).toNat*(-b).toNat : Nat) : Int) -
    ((a.toNat*(-b).toNat+(-a).toNat*b.toNat : Nat) : Int) := by
  have ha : a = (a.toNat : Int) - (-a).toNat := by omega
  have hb : b = (b.toNat : Int) - (-b).toNat := by omega
  conv => lhs;rw [ha,hb]
  simp only [Int.natCast_add,Int.natCast_mul]
  grind

theorem mul (a : Signed src x f) (b : Signed src x g) :
    Signed src x (fun i => f i*g i) :=
  of_parts ((a.pos.mul b.pos).add (a.negPart.mul b.negPart))
    ((a.pos.mul b.negPart).add (a.negPart.mul b.pos)) (fun _ => expand _ _)

end Signed
end KMST.RAM
