import KMST.Test.Root

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth

structure Branch (q : Scale) (G : Graph) (v : Nat) (vs : List Nat) (es : List Edge) (p : Stub) :
    Prop extends Sound q G v p where
  sub : p.labels ⊆ vs
  light : p.weight q < threshold q
  cost : p.net q ≤ due q vs es

variable {q : Scale} {G : Graph} {vs l s : List Nat} {es ls rs : List Edge}
  {v : Nat} {e : Edge} {t : Tree}

theorem light_sum {a b c : Rat} (x : a < c) (y : b < c) : a+b ≤ 2*c := by grind
theorem light_le {a c : Rat} (x : a < c) (pos : 0 < c) : a ≤ 2*c := by grind
theorem cost_sum {x a b c d : Rat} (h : a ≤ b) (k : c ≤ d) : x+a+c ≤ x+b+d := by grind
theorem unless_lt {a b : Rat} (h : ¬ a < b) : b ≤ a := by grind

theorem Scale.Valid.small (ok : q.Valid G) : q.upper < threshold q := by
  have one : 1 < multiplier := multiplier_gt
  have le := Rat.mul_lt_mul_of_pos_right one ok.2.2.1
  rw [Rat.one_mul] at le;exact le

theorem leaf_branch (tree : Shape G v [v] []) (f : Failed q G) :
    ∃ a, Branch q G v [v] [] a ∧ a.tip = v := by
  let p : Stub := ⟨v,[v].filter q.active,[]⟩
  have valid := List.mem_range.mp (tree.valid List.mem_cons_self)
  have span : Metric.Spans [v] [] (p.tip :: p.labels) := by
    intro _ start _ u hu
    rcases List.mem_cons.mp hu with rfl|mem
    · exact start _ List.mem_cons_self
    · exact start _ (List.mem_filter.mp mem).1
  refine ⟨p,⟨⟨valid,valid,tree.labels q,by simp [p],span⟩,
    List.filter_sublist.subset,?_,Rat.le_refl⟩,rfl⟩
  change total q.h ([v].filter q.active) < _
  rw [List.filter_cons]
  split
  · rename_i yes
    rw [List.filter_nil,total,total,Rat.add_zero]
    exact (show ∀ x y z : Rat, x ≤ y → y < z → x < z by intros;grind)
      _ _ _ (f.ok.1.2.2.2 v ⟨valid,yes⟩).2 f.ok.1.small
  · exact f.ok.1.pos

theorem branch_pair {a b : Stub} (f : Failed q G)
    (left : Branch q G e.u l ls a) (right : Branch q G e.v s rs b)
    (he : e ∈ G.oriented) (nd : (l ++ s).Nodup) :
    ∃ c, Branch q G e.u (l ++ s) (e :: (ls ++ rs)) c ∧ c.tip = e.u := by
  let c := combine e a b e.u
  have sound : Sound q G e.u c := left.toSound.combine right.toSound he
    (.inr (.inr rfl)) (nd_union nd left.good.nd right.good.nd left.sub right.sub)
  have le : c.net q ≤ due q (l ++ s) (e :: (ls ++ rs)) := by
    rw [due_join,show c.net q = _ from combine_price q e a b e.u]
    exact cost_sum left.cost right.cost
  by_cases small : c.weight q < threshold q
  · refine ⟨c,⟨sound,?_,small,le⟩,rfl⟩
    intro u hu
    rcases List.mem_append.mp hu with h|h
    · exact List.mem_append_left _ (left.sub h)
    · exact List.mem_append_right _ (right.sub h)
  have hi : c.weight q ≤ 2 * threshold q := by
    rw [show c.weight q = _ from combine_weight q e a b e.u];exact light_sum left.light right.light
  have free := sound.drop f (unless_lt small) hi
  refine ⟨blank e.u,⟨blank_ok _ left.root,by simp [blank],f.ok.1.pos,?_⟩,rfl⟩
  rw [blank_net];exact Rat.le_trans free le

theorem Shape.branch (tree : Shape G v vs es) (f : Failed q G) :
    ∃ a, Branch q G v vs es a ∧ a.tip = v := by
  have fork := tree.fork
  induction fork with
  | leaf => exact leaf_branch tree f
  | join _ l r ih jh =>
    obtain ⟨left,right,he⟩ := children l r tree
    obtain ⟨a,ha,_⟩ := ih left
    obtain ⟨b,hb,_⟩ := jh right
    exact branch_pair f ha hb he tree.nd

theorem Failed.root_bound (f : Failed q G) (tree : Builds G t.vertices t.edges)
    (root : q.root ∈ t.vertices) {us : List Nat} (lab : Labeled q G us) (incl : us ⊆ t.vertices) :
    reward * total q.h us ≤ t.cost := by
  obtain ⟨vs,es,sh,sub,price⟩ := rooted tree root
  obtain ⟨a,b,_⟩ := sh.branch f
  have nn := b.toSound.rooted f (light_le b.light f.ok.1.pos)
  have le := Rat.le_trans (Rat.le_trans nn b.cost) (sh.due_le f.ok.1 sub price lab incl)
  exact (show ∀ a b : Rat, 0 ≤ a-b → b ≤ a by intros;grind) _ _ le

end KMST.Test
