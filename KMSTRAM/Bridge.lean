import KMSTRAM.Fast
import KMSTRAM.Goal
import KMST.Test.Solve

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open WordRAM Bit Driver
set_option autoImplicit false

theorem encoded_tree {G : Graph} {t : Tree} {k : Nat} (h : Feasible G k t) :
    t.encode.length + 4 = 5*k := by
  have count (es : List Edge) : (es.flatMap Edge.encode).length = 4*es.length := by
    induction es with
    | nil => rfl
    | cons a es ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,ih]
      have : a.encode.length = 4 := rfl
      omega
  rw [Tree.encode,List.length_append,count]
  have := h.tree.count
  have := h.quota
  omega

structure Instance where
  G : Graph
  k : Nat
  conn : Connected G
  pos : 0 < k
  cap : k ≤ G.n

def Instance.input (i : Instance) := i.G.encode i.k
def Instance.answer (i : Instance) := Test.solve i.G i.k
def Instance.data (i : Instance) := words i.input

def Realized := Fast Instance.input Instance.data (fun i => words i.answer.encode)

theorem general_run {ι : Type} {src dst : ι → List Nat}
    (base : ∀ xs, FitsBase (wordSize 1 xs) xs)
    (h : Fast src (fun i => words (src i)) (fun i => words (dst i)))
    (cap : Bound src (fun i => (dst i).length)) :
    ∃ (p : Program) (c K e : Nat), 0 < c ∧ p.IsDeterministic ∧
      ∀ i ω, ∃ k ≤ envelope K e (bits (src i)),
        RunsTo (wordSize c (src i)) p (src i) ω (dst i) k := by
  obtain ⟨code,f,hf,go⟩ := h
  obtain ⟨g,hg,out⟩ := cap
  have bill := ((((Poly.fixed 52).mul Poly.input).add hf).add
    ((Poly.fixed 42).mul hg)).add (Poly.fixed 49)
  obtain ⟨c,hc,width⟩ := address_width bill
  obtain ⟨K,e,time⟩ := bill
  refine ⟨wrap code,c,K,e,hc,wrap_det code,?_⟩
  intro i ω
  have eq : c * wordSize 1 (src i) = wordSize c (src i) := by
    unfold wordSize
    rw [Nat.one_mul]
  have fits : FitsBase (wordSize c (src i)) (src i) := by
    rw [← eq]
    exact Nat.lt_of_lt_of_le (base _) (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_left _ hc))
  have room := width _ _ (base (src i))
  rw [eq] at room
  have sz := length_le_bits (src i)
  have len : (dst i).length ≤ g (bits (src i)) := out i
  obtain ⟨k,b,r⟩ := wrap_run (ys := dst i) (xs := src i) (go i _ fits (by omega)) (by omega) ω
  have bill : k ≤ 52*bits (src i)+f (bits (src i))+42*g (bits (src i))+49 := by omega
  exact ⟨k,Nat.le_trans bill (time (bits (src i))),r⟩

theorem answer_length : Bound Instance.input (fun i => i.answer.encode.length) := by
    refine ((Bound.const _ 5).mul (Bound.input _)).mono ?_
    intro i
    have len : i.answer.encode.length + 4 = 5*i.k :=
      encoded_tree (Test.approximation i.conn i.pos i.cap).1
    have bound : i.k ≤ bits i.input := Nat.le_trans i.cap (vertices_le_bits i.conn i.k)
    omega

theorem realized_claim (base : ∀ xs, FitsBase (wordSize 1 xs) xs)
    (h : Realized) : Machine.ClaimAt target := by
  obtain ⟨p,c,K,e,hc,det,run⟩ := general_run (src := Instance.input)
    (dst := fun i => i.answer.encode) base h answer_length
  refine ⟨p,c,K,e,hc,det,?_⟩
  intro G k conn pos le ω
  obtain ⟨t,bill,r⟩ := run ⟨G,k,conn,pos,le⟩ ω
  exact ⟨Test.solve G k,t,r,bill,Test.approximation conn pos le⟩

end KMST.RAM
