import KMST.Test.Stem

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth

variable {q : Scale} {G : Graph} {l s : List Nat} {ls rs : List Edge}
  {e : Edge} {p a b : Stub} {bs : Chain} {v y : Nat}

theorem Stem.left (stem : Stem q G e.u y l a bs) (branch : Branch q G e.v s rs b)
    (he : e ∈ G.oriented) (nd : (l ++ s).Nodup) :
    Stem q G e.u y (l ++ s) (combine e a b a.tip) bs := by
  have mem : a.labels ⊆ l := fun _ h => stem.sub (List.mem_append_left _ h)
  have sound := stem.toSound.combine branch.toSound he (.inl rfl)
    (nd_union nd stem.good.nd branch.good.nd mem branch.sub)
  refine ⟨sound,stem.endpt,stem.route,?_,?_⟩
  · have dis := nd_union nd stem.nd branch.good.nd stem.sub branch.sub
    change ((a.labels ++ b.labels) ++ ids bs).Nodup
    rw [List.append_assoc] at dis ⊢
    exact ((List.perm_append_comm (l₁ := ids bs) (l₂ := b.labels)).append_left a.labels).nodup_iff.mp dis
  · intro u hu
    rcases List.mem_append.mp hu with first|last
    · rcases List.mem_append.mp first with h|h
      · exact List.mem_append_left _ (mem h)
      · exact List.mem_append_right _ (branch.sub h)
    · exact List.mem_append_left _ (stem.sub (List.mem_append_right _ last))

theorem Stem.right (stem : Stem q G e.v y s b bs) (branch : Branch q G e.u l ls a)
    (he : e ∈ G.oriented) (nd : (l ++ s).Nodup) :
    Stem q G e.u y (l ++ s) (combine e a b b.tip) bs := by
  have mem : b.labels ⊆ s := fun _ h => stem.sub (List.mem_append_left _ h)
  have sound := branch.toSound.combine stem.toSound he (.inr (.inl rfl))
    (nd_union nd branch.good.nd stem.good.nd branch.sub mem)
  refine ⟨sound,stem.endpt,stem.route,?_,?_⟩
  · change ((a.labels ++ b.labels) ++ ids bs).Nodup
    rw [List.append_assoc]
    exact nd_union nd branch.good.nd stem.nd branch.sub stem.sub
  · intro u hu
    rcases List.mem_append.mp hu with first|last
    · rcases List.mem_append.mp first with h|h
      · exact List.mem_append_left _ (branch.sub h)
      · exact List.mem_append_right _ (mem h)
    · exact List.mem_append_right _ (stem.sub (List.mem_append_right _ last))

def allowance (q : Scale) (n : Nat) := 12 * threshold q * ((n:Rat) - 1)

structure Projection (q : Scale) (G : Graph) (B : Nat → Bool)
    (v : Nat) (vs : List Nat) (es : List Edge) where
  top : Nat
  partialBlock : Stub
  route : Chain
  network : List Edge
  sound : Stem q G v top vs partialBlock route
  light : partialBlock.weight q < threshold q
  input : network ⊆ (change q G).oriented
  spans : Metric.Spans [top] network (vs.filter B)
  cost : total Edge.weight network + stemCost q G top partialBlock route ≤
    due q vs es + allowance q (vs.countP B)

variable {B : Nat → Bool}

theorem Projection.leaf (tree : Shape G v [v] []) (f : Failed q G) (mark : B v = true) :
    Nonempty (Projection q G B v [v] []) := by
  obtain ⟨a,h,tip⟩ := leaf_branch tree f
  refine ⟨⟨v,a,[],[],⟨h.toSound,h.root,by simp,?_,?_⟩,h.light,by simp,?_,?_⟩⟩
  · simpa [ids] using h.good.nd
  · simpa [ids] using h.sub
  · simpa [mark] using (show Metric.Spans [v] [] [v] from fun _ h _ => h)
  · have eq : allowance q ([v].countP B) = 0 := by
      have one : ([v].countP B : Rat) - 1 = 0 := by simp [mark];decide +kernel
      rw [allowance,one,Rat.mul_zero]
    rw [eq,total,Rat.zero_add,Rat.add_zero,stemCost,fare,tip,same_distance f.conn h.root,Rat.add_zero]
    exact h.cost

private theorem left_cost {x a b c d f g h i j : Rat}
    (old : x+(a+b) ≤ c+d) (inc : f ≤ g) (close : h ≤ i+a+f+b) (eq : j = i+c+g) :
    x+h ≤ j+d := by grind

private theorem right_cost {x a b c d f g h i j : Rat}
    (old : x+(a+b) ≤ c+d) (inc : f ≤ g) (close : h ≤ i+f+a+b) (eq : j = i+g+c) :
    x+h ≤ j+d := by grind

theorem Projection.left (f : Failed q G) (pr : Projection q G B e.u l ls)
    (br : Branch q G e.v s rs b) (he : e ∈ G.oriented) (nd : (l ++ s).Nodup)
    (off : s.filter B = []) :
    Nonempty (Projection q G B e.u (l ++ s) (e :: (ls ++ rs))) := by
  have next := pr.sound.left br he nd
  obtain ⟨p,bs,stem,small,le⟩ := next.close f (by
    rw [combine_weight];exact light_sum pr.light br.light)
  refine ⟨⟨pr.top,p,bs,pr.network,stem,small,pr.input,?_,?_⟩⟩
  · rw [List.filter_append,off,List.append_nil]
    exact pr.spans
  · have size : (l ++ s).countP B = l.countP B := by
      rw [List.countP_append,List.countP_eq_length_filter (l := s),off];rfl
    rw [size]
    unfold stemCost at le
    rw [combine_price] at le
    exact left_cost pr.cost br.cost le (due_join q e l s ls rs)

theorem Projection.right (f : Failed q G) (pr : Projection q G B e.v s rs)
    (br : Branch q G e.u l ls a) (he : e ∈ G.oriented) (nd : (l ++ s).Nodup)
    (off : l.filter B = []) :
    Nonempty (Projection q G B e.u (l ++ s) (e :: (ls ++ rs))) := by
  have next := pr.sound.right br he nd
  obtain ⟨p,bs,stem,small,le⟩ := next.close f (by
    rw [combine_weight];exact light_sum br.light pr.light)
  refine ⟨⟨pr.top,p,bs,pr.network,stem,small,pr.input,?_,?_⟩⟩
  · rw [List.filter_append,off,List.nil_append]
    exact pr.spans
  · have size : (l ++ s).countP B = s.countP B := by
      rw [List.countP_append,List.countP_eq_length_filter (l := l),off,List.length_nil,Nat.zero_add]
    rw [size]
    unfold stemCost at le
    rw [combine_price] at le
    exact right_cost pr.cost br.cost le (due_join q e l s ls rs)

end KMST.Test
