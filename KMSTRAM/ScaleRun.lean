import KMSTRAM.SteinerRun

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open Growth Param Search
set_option autoImplicit false

variable {ι κ : Type} {src : ι → List Nat} {x y : ι → Data}
  {i : ι → Input} {p u : ι → Form} {t : ι → Rat} {k n : ι → Nat}
  {G H : ι → Graph} {M : Nat} {us vs : ι → List Nat} {v r : ι → Nat}
  {a : ι → Tree} {es : ι → List Edge} {q : ι → KMST.Test.Scale}
  {E : ι → PrizeFlow.Set} {c : ι → PrizeFlow.Connection} {l : ι → PrizeFlow.Labels}

def heights (n : Nat) (l : PrizeFlow.Labels) := row fraction ((List.range n).map l)

theorem Fast.heightAt (data : Fast src x (fun j => heights (n j) (l j)))
    (cap : Bound src n) (key : Fast src x (fun j => .atom (v j))) (valid : ∀ j, v j < n j) :
    Fast src x (fun j => fraction (l j (v j))) := by
  unfold heights at data
  have run := data.nth key (cap.mono (by simp)) (by simpa using valid)
  exact run.congr (by intro j;simp)

structure ScaleRun (src : ι → List Nat) (x : ι → Data) (G : ι → Graph) (q : ι → Test.Scale)
    (M : Nat) : Prop extends GraphRun src x G where
  root : Fast src x (fun j => .atom (q j).root)
  height : Fast src x (fun j => heights (G j).n (q j).h)
  active : Fast src x (fun j => row Data.atom ((List.range (G j).n).filter (q j).active))
  upper : Fast src x (fun j => fraction (q j).upper)
  cap : Fast src x (fun j => .atom (q j).cap)
  limit : ∀ j, (q j).cap ≤ M

namespace ScaleRun
variable (h : ScaleRun src x G q M)
include h

theorem reindex (ix : κ → ι) {arg : κ → Data}
    (prev : Fast (fun j => src (ix j)) arg (fun j => x (ix j))) (s : Space (fun j => src (ix j)) arg) :
    ScaleRun (fun j => src (ix j)) arg (fun j => G (ix j)) (fun j => q (ix j)) M :=
  ⟨h.toGraphRun.change ix prev s,prev.comp (h.root.pull ix),prev.comp (h.height.pull ix),
    prev.comp (h.active.pull ix),prev.comp (h.upper.pull ix),prev.comp (h.cap.pull ix),
    fun j => h.limit (ix j)⟩

theorem each {α : Type} {xs : ι → List α} {e : α → Data}
    (b : Fast src x (fun j => row e (xs j))) :
    ScaleRun (fun m : Slots xs => src m.1) (fun m => .pair (x m.1) (e (item xs m)))
      (fun m => G m.1) (fun m => q m.1) M :=
  h.reindex (fun m : Slots xs => m.1) (Fast.id _ _).fst (b.slots h.space)

theorem value (key : Fast src x (fun j => .atom (v j))) (valid : ∀ j, v j < (G j).n) :
    Fraction src x (fun j => (q j).h (v j)) :=
  (h.height.heightAt h.order key valid).price h.space

theorem listed (key : Fast src x (fun j => .atom (v j))) (valid : ∀ j, v j < (G j).n) :
    Decides src x (fun j => (q j).active (v j)) :=
  (Decides.mem key h.active (h.active.len h.space)).congr (by intro j;simp [valid j])

theorem sum (list : Fast src x (fun j => row Data.atom (us j)))
    (valid : ∀ j, us j ⊆ List.range (G j).n) :
    Fraction src x (fun j => total (q j).h (us j)) :=
  list.total h.space (fun j => (q j).h) (by
    exact ((h.each list).value (Fast.id _ _).snd
      (fun m => List.mem_range.mp (valid m.1 (item_mem us m)))).run)

theorem allowed (list : Fast src x (fun j => row Data.atom (us j)))
    (valid : ∀ j, us j ⊆ List.range (G j).n) :
    Decides src x (fun j => ∀ v ∈ us j, (q j).active v = true) :=
  Decides.dall list h.space (fun j v => (q j).active v = true) (by
    exact (h.each list).listed (Fast.id _ _).snd
      (fun m => List.mem_range.mp (valid m.1 (item_mem us m))))

theorem choices :
    Fast src x (fun j => row (row Data.atom) (Test.words (List.range (G j).n) (min (G j).n (q j).cap))) :=
  h.vertices.enumerate (h.vertices.len h.space)
    (h.count.min ⟨h.cap,(Bound.const _ M).mono h.limit⟩)
    (M := M) (fun j => Nat.le_trans (Nat.min_le_right _ _) (h.limit j))

end ScaleRun

end KMST.RAM
