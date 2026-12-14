import KMST.Bit.Rational
import KMST.Param.Locate
import KMST.Driver

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! The size bounds are uniform over all keys of the outer enumeration,
without any assumption on which guess is correct. -/
namespace KMST.Bit
open Param Growth Driver

variable {G : Graph} {k n m d N : Nat} {e : Edge} {R A : List Nat} {B : Rat} {i : Input}

theorem edge (k : Nat) (he : e ∈ G.oriented) : Small (bits (G.encode k)) e.weight := by
  have original {f : Edge} (hf : f ∈ G.edges) : Small (bits (G.encode k)) f.weight := by
    have le {x : Nat} (hx : x ∈ f.encode) : x ≤ 2^bits (G.encode k) :=
      Nat.le_of_lt (word_bound (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨f,hf,hx⟩)))))
    exact ⟨le (by simp [Edge.encode]),le (by simp [Edge.encode])⟩
  rcases List.mem_append.mp he with h|h
  · exact original h
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp h
  exact original (f := f) hf

def metricBits (N : Nat) := (N+1)*N

theorem closure_edge (k : Nat) (conn : Connected G) (valid : Metric.Region G R)
    (he : e ∈ (Metric.closure G R).oriented) :
    Small (metricBits (bits (G.encode k))) e.weight := by
  obtain ⟨walk,len,eq⟩ := Metric.paths_spec conn valid he
  rw [← eq]
  apply (Small.sum (fun _ hx => edge k (walk.input hx))).mono
  exact Nat.mul_le_mul_left _ (Nat.le_trans len (Nat.le_trans (Nat.sub_le _ _)
    (vertices_le_bits conn k)))

theorem closure_size (k : Nat) (conn : Connected G) (valid : Metric.Region G R) :
    (Metric.closure G R).n ≤ bits (G.encode k) ∧
    (Metric.closure G R).edges.length ≤ (bits (G.encode k))^2 := by
  have small := length_subset (ys := List.range G.n) valid.distinct
    (fun v hv => List.mem_range.mpr (valid.valid v hv))
  rw [List.length_range] at small
  have le := Nat.le_trans small (vertices_le_bits conn k)
  have calcLen (xs : List Nat) :
      (xs.flatMap (fun x => (List.range R.length).map (Metric.link G R x))).length =
        xs.length*R.length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  refine ⟨le,?_⟩
  simp only [Metric.closure,calcLen,List.length_range,Nat.pow_two]
  exact Nat.mul_le_mul le le

def priceStepBits := storage (1+explicit.eta)
def factorBits := storage (4*(1+explicit.eta)) + storage (1-explicit.d)

def guessBits (N : Nat) := 4 * (priceStepBits * (resolution*N))

theorem guess (mem : (B,A) ∈ keys n N d) : Small (guessBits N) B := by
  obtain ⟨q,grid,inside⟩ := List.mem_flatMap.mp mem
  obtain ⟨_,_,pair⟩ := List.mem_map.mp inside
  cases pair
  obtain ⟨j,hj,eq⟩ := List.mem_map.mp grid
  rw [← eq]
  have fit : Small priceStepBits (1+explicit.eta) := stored _
  have low := (Small.one 0).div (fit.pow (resolution*N))
  have := List.mem_range.mp hj
  apply (low.mul (fit.pow j)).mono
  have mul := Nat.mul_le_mul_left priceStepBits (Nat.le_of_lt_succ this)
  rw [show priceStepBits*(3*(resolution*N)) = 3*(priceStepBits*(resolution*N)) by
    rw [← Nat.mul_assoc,Nat.mul_comm priceStepBits 3,Nat.mul_assoc]] at mul
  unfold guessBits
  omega

theorem Small.upper (small : Small m B) : Small (factorBits+m) (First.upper B) :=
  Small.mul ((stored (4*(1+explicit.eta))).mono (Nat.le_add_right _ _)) small

theorem Small.threshold (small : Small m B) : Small (factorBits+m) (KMST.threshold explicit B) :=
  Small.mul ((stored (1-explicit.d)).mono (Nat.le_add_left _ _)) small

theorem data_size {xs : List Rat} (h : ∀ x ∈ xs, Small n x) :
    digits xs ≤ xs.length * (2*(n+1)) := by
  induction xs with
  | nil => simp [digits]
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp h
    rw [digits,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih tail) head.width

def dataBits (m n l : Nat) := (l+4) * (2*(factorBits+m+n+1))

theorem first_size (sb : Small m B) (es : ∀ e ∈ i.G.edges, Small n e.weight) :
    First.digitsFor i B ≤ dataBits m n i.G.edges.length := by
  have fit : ∀ x ∈ data i (First.priceLine B) (First.cutoff B), Small (factorBits+m+n) x := by
    intro x hx
    simp only [data,First.priceLine,First.cutoff,Search.Form.constant,List.mem_cons] at hx
    rcases hx with rfl|rfl|rfl|rfl|mem
    · exact .zero _
    · exact sb.upper.mono (by omega)
    · exact sb.threshold.mono (by omega)
    · exact .zero _
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    exact (es _ he).mono (by omega)
  have le := data_size fit
  simp only [data,List.length_cons,List.length_map] at le
  exact le

def firstBits (N : Nat) := dataBits (guessBits N) (metricBits N) (N^2)

theorem first_input (conn : Connected G) (mem : (B,A) ∈ keys G.n (bits (G.encode k)) d)
    (reg : Metric.Region G R) (eq : i.G = Metric.closure G R) :
    First.digitsFor i B ≤ firstBits (bits (G.encode k)) ∧ i.G.n ≤ bits (G.encode k) := by
  obtain ⟨num,len⟩ := closure_size k conn reg
  rw [← eq] at num len
  have widths (e : Edge) (he : e ∈ i.G.edges) := closure_edge k conn reg
    (e := e) (List.mem_append_left _ (by rw [← eq];exact he))
  exact ⟨Nat.le_trans (first_size (guess mem) widths) (Nat.mul_le_mul_right _
    (Nat.add_le_add_right len 4)),num⟩

end KMST.Bit
