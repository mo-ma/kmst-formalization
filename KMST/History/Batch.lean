import KMST.History.Operation

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Reassign and compress all histories for one connection. The
operation can have different representatives in different parent rows.
Its frozen amount and the comparator's charged decrease are shared. -/
namespace KMST.Support
variable {α β : Type} {xs : List (Weight α)}

def push (f : α → β) (xs : List (Weight α)) := xs.map (Weight.map f)

theorem Law.push (law : Law xs) (f : α → β) : Law (Support.push f xs) := by
  constructor
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact law.1 _ hx
  · rw [Support.push,Growth.total_map];exact law.2

theorem push_avg (f : α → β) (g : β → Rat) (h : α → Rat)
    (eq : ∀ d ∈ xs, g (f d.item) = h d.item) : avg (push f xs) g = avg xs h := by
  rw [push,avg_map]
  apply avg_congr
  intro a ha
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
  exact eq _ hd

end KMST.Support

namespace KMST.History
open Growth Support
variable {α β : Type}

def extend (op : α → Operation) (out : α → Nat → β) (b : Rat) (a : α) :=
  push (out a) ((op a).children b)

def reassign (n : Nat) (op : α → Operation) (out : α → Nat → β)
    (acct : β → Nat → Rat) (b : Rat) (xs : List (Weight α)) :=
  update (List.range n) acct (extend op out b) xs

theorem reassign_spec {op : α → Operation} {out : α → Nat → β} {acct : β → Nat → Rat}
    {n : Nat} {us : List Nat} {p : Parameters} {xs : List (Weight α)} {P U D F E : Rat}
    (book : Book p P U D xs (fun a => total (op a).oldAccount us))
    (lo : 0 < p.beta) (hi : p.beta ≤ 1) (nd : us.Nodup) (sub : us ⊆ List.range n)
    (legal : ∀ d ∈ xs, (op d.item).Legal)
    (size : ∀ d ∈ xs, (op d.item).n = n)
    (agrees : ∀ d ∈ xs, ∀ c ∈ (op d.item).children p.beta,
      acct (out d.item c.item) = (op d.item).account p.beta c.item)
    (charges : ∀ d ∈ xs, let a := op d.item
      a.freeze p.beta = F ∧ ∃ touch : Bool, (if touch then a.D else 0) = E ∧
        (touch = false → ∀ u ∈ us, u ∉ a.ids)) :
    let ys := reassign n op out acct p.beta xs
    Book p P (U+F) (D+E) ys (onSet acct us) ∧
    ys.length ≤ n + 1 ∧ (branch (extend op out p.beta) xs).length ≤ xs.length*n ∧
    ∀ y ∈ ys, ∃ d ∈ xs, ∃ c ∈ (op d.item).children p.beta, y.item = out d.item c.item := by
  have laws : ∀ d ∈ xs, Law (extend op out p.beta d.item) :=
    fun d hd => ((legal d hd).law lo hi).1.push _
  obtain ⟨_,len,survive,_⟩ := update_spec (List.range n) acct book.law laws
  rw [List.length_range] at len
  refine ⟨book.branch _ _ laws sub F E ?_,len,branch_size ?_,?_⟩
  · intro d hd
    obtain ⟨frozen,touch,delta,miss⟩ := charges d hd
    have eq := push_avg (xs := (op d.item).children p.beta) (out d.item) (onSet acct us)
      (onSet ((op d.item).account p.beta) us) (by
        intro c hc;unfold onSet;rw [agrees _ hd _ hc])
    have le := (legal d hd).charged lo hi nd touch miss
    rw [delta,frozen] at le
    rw [extend,eq];exact le
  · intro d hd
    rw [extend,push,List.length_map,← size _ hd]
    exact ((legal _ hd).law lo hi).2.1
  · intro y hy
    obtain ⟨d,hd,c,hc,eq⟩ := survive y hy
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hc
    exact ⟨_,hd,w,hw,eq⟩

end KMST.History
