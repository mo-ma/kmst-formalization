import KMST.Bit.Allocate
import KMST.Bit.Execution

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.Bit
open History Support

def rowBits (n p : Nat) := n+p+1+p+(storage explicit.beta)+1+1

variable {d n p : Nat} {ws : List Window} {vs : List Nat} {bal : Nat → Rat}

theorem candidates_fit (len : ws.length ≤ 2^p) (cap : vs.length ≤ 2^p)
    (clean : Clean ws vs) (fit : ∀ w ∈ ws, On d n w.width)
    (funds : ∀ v, On d n (bal v)) :
    ∀ x ∈ candidates ws vs bal explicit.beta, RowFit (d*explicit.beta.den) (rowBits n p) x := by
  let T := horizon ws vs bal explicit.beta
  have time : On d (n+p) (elapsed ws) := On.sum fit len
  have pay : On d (n+p) (total bal vs) := On.sum (fun v _ => funds v) cap
  have drop : On d (n+p+1+p) (decrease ws) := by
    refine On.sum ?_ len
    intro w hw
    obtain ⟨_,nd,sub,_⟩ := clean w hw
    have bound := Nat.le_trans (length_subset nd sub) cap
    exact ((fit _ hw).times bound).minus ((fit _ hw).mono (Nat.le_add_right _ _))
  have bonus := drop.mul (On.self beta_size)
  have high : On (d*explicit.beta.den) (n+p+1+p+(storage explicit.beta)+1) T := by
    unfold T horizon
    rw [Rat.mul_comm explicit.beta]
    exact (((time.plus pay).widen beta_size.2).mono (by omega)).plus bonus
  intro x hx
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp hx
  have previous : On d (n+p) (old ws v) := by
    refine On.sum ?_ len
    intro w hw
    split
    · exact fit _ hw
    · exact .zero _ _
  have sub : before ws v ⊆ ws := List.takeWhile_subset _
  have shorter : (before ws v).length ≤ 2^p := Nat.le_trans (List.takeWhile_sublist _).length_le len
  have low : On d (n+p) (entry ws v) := On.sum (fun _ hw => fit _ (sub hw)) shorter
  refine ⟨((previous.plus ((funds v).mono (Nat.le_add_right _ _))).widen beta_size.2).mono
      (by unfold rowBits;omega),
    high.minus ((low.widen beta_size.2).mono (by omega)),?_⟩
  intro u
  have early : On d (n+p) (prior ws v u) := by
    refine On.sum ?_ shorter
    intro w hw
    split
    · exact fit _ (sub hw)
    · exact .zero _ _
  exact (early.widen beta_size.2).mono (by unfold rowBits;omega)

theorem children_bits {a : Operation} (legal : a.Legal) (dp : 0 < d) (dl : d ≤ 2^n)
    (len : a.past.length ≤ 2^p) (cap : a.n ≤ 2^p)
    (fit : ∀ s ∈ a.past, On d n s.width)
    (funds : ∀ v, On d n (a.funds v)) :
    ∀ w ∈ a.children explicit.beta, Small (allocStep (rowBits n p) * a.n) w.mass := by
  have ids : a.ids.length ≤ a.n :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_range)
  have size : (windows a.views).length ≤ 2^p := by
    rw [windows,List.length_map,Operation.views,← List.length_map (f := View.base),base_eq]
    exact len
  have good (w : Window) (hw : w ∈ windows a.views) : On d n w.width := by
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hw
    exact fit _ (Operation.source hv)
  have data := candidates_fit size (Nat.le_trans ids cap) legal.geometry.clean good funds
  have bound : d*explicit.beta.den ≤ 2^rowBits n p := by
    apply Nat.le_trans (Nat.mul_le_mul dl beta_size.2)
    rw [← Nat.pow_add];exact Nat.pow_le_pow_right (by decide) (by unfold rowBits;omega)
  rw [Operation.children]
  split
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact .one _
  intro w hw
  have result := choices_bits data (Nat.mul_pos dp explicit.beta.den_pos) bound _ hw
  rw [candidates,List.length_map,(sort_spec _ _).1.length_eq] at result
  exact result.mono (Nat.mul_le_mul_left _ ids)

theorem pool_bits {a : Pool} (len : a.incoming.length ≤ 2^p) (dp : 0 < d) (dl : d ≤ 2^n)
    (fit : ∀ v, On d n (a.funds v)) :
    ∀ w ∈ a.draw, Small (n+(n+p)) w.mass := by
  have q : On d (n+p) a.amount := On.sum (fun _ _ => fit _) len
  rw [Pool.draw]
  split
  · intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact .one _
  intro w hw
  obtain ⟨u,_,rfl⟩ := List.mem_map.mp hw
  exact ((fit u).small dp dl).div
    (q.small dp (Nat.le_trans dl (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))))

end KMST.Bit
