import KMST.Test.Grow

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth

variable {q : Scale} {G : Graph} {v : Nat} {B : Nat → Bool}
  {vs l s : List Nat} {es ls rs : List Edge} {e : Edge}

private theorem join_cost {n a b l c m d f r g h i w : Rat}
    (left : n+a ≤ b+l) (right : m+d ≤ f+r)
    (pay : c ≤ 6*w + a) (other : g ≤ 6*w + d)
    (eq : h = l+r+12*w) :
    i+(c+(g+(n+m)))+0 ≤ i+b+f+h := by grind

theorem allowance_add (q : Scale) (n m : Nat) :
    allowance q (n+m) = allowance q n + allowance q m + 12*threshold q := by
  simp only [allowance,Rat.natCast_add];grind

theorem Projection.join (f : Failed q G) (a : Projection q G B e.u l ls)
    (b : Projection q G B e.v s rs) (he : e ∈ G.oriented) :
    Nonempty (Projection q G B e.u (l ++ s) (e :: (ls ++ rs))) := by
  have src := a.sound.root
  have dst := b.sound.root
  let left := link q G e.u a.top
  let right := link q G e.v b.top
  let graph := e :: left :: right :: (a.network ++ b.network)
  refine ⟨⟨e.u,blank e.u,[],graph,empty_stem _ src _,f.ok.1.pos,?_,?_,?_⟩⟩
  · refine List.cons_subset.mpr ⟨kept q G he,List.cons_subset.mpr
      ⟨link_mem _ src a.sound.endpt,List.cons_subset.mpr ⟨link_mem _ dst b.sound.endpt,?_⟩⟩⟩
    intro w hw
    rcases List.mem_append.mp hw with hw|hw
    · exact a.input hw
    · exact b.input hw
  · intro S start closed u hu
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp closed
    obtain ⟨lc,tail'⟩ := List.forall_mem_cons.mp tail
    obtain ⟨rc,last⟩ := List.forall_mem_cons.mp tail'
    have base := start _ List.mem_cons_self
    have ltop : S a.top = true := lc.symm.trans base
    have rtop : S b.top = true := rc.symm.trans (first.symm.trans base)
    rw [List.filter_append] at hu
    rcases List.mem_append.mp hu with hl|hr
    · exact a.spans S (by simp [ltop]) (fun _ h => last _ (List.mem_append_left _ h)) _ hl
    · exact b.spans S (by simp [rtop]) (fun _ h => last _ (List.mem_append_right _ h)) _ hr
  · rw [empty_cost q f.conn src,due_join,List.countP_append]
    simp only [graph,total,total_append]
    exact join_cost a.cost b.cost (a.sound.link_le f a.light) (b.sound.link_le f b.light)
      (allowance_add q _ _)

theorem Shape.project (tree : Shape G v vs es) (f : Failed q G) (marked : vs.filter B ≠ []) :
    Nonempty (Projection q G B v vs es) := by
  have fork := tree.fork
  induction fork with
  | leaf v =>
    apply Projection.leaf tree f
    cases eq : B v
    · simp [eq] at marked
    · rfl
  | @join l s ls rs e a b ih jh =>
    obtain ⟨left,right,he⟩ := children a b tree
    rw [List.filter_append] at marked
    by_cases hl : l.filter B = []
    · have hr : s.filter B ≠ [] := by simpa [hl] using marked
      obtain ⟨pr⟩ := jh right hr
      obtain ⟨_,br,_⟩ := left.branch f
      exact Projection.right f pr br he tree.nd hl
    obtain ⟨pr⟩ := ih left hl
    by_cases hr : s.filter B = []
    · obtain ⟨_,br,_⟩ := right.branch f
      exact Projection.left f pr br he tree.nd hr
    obtain ⟨other⟩ := jh right hr
    exact Projection.join f pr other he

theorem Projection.network_cost (pr : Projection q G B v vs es) (f : Failed q G) :
    total Edge.weight pr.network ≤ due q vs es + allowance q (vs.countP B) + 2*threshold q := by
  exact (show ∀ n x c d : Rat, n+x ≤ c → 0 ≤ x+d → n ≤ c+d by intros;grind)
    _ _ _ _ pr.cost (pr.sound.loss f pr.light)

def penalty (q : Scale) := 14 * threshold q

private theorem fee_bound {l : Rat} (pos : 0 < l) (a n : Nat) (hn : 0 < n) (le : a ≤ n+1) :
    12*l * ((a:Rat)-1) + 2*l ≤ 14*l * (n:Rat) := by
  have size := Rat.natCast_le_natCast.mpr le
  rw [Rat.natCast_add] at size
  have one : (1:Rat) ≤ n := Rat.natCast_le_natCast.mpr hn
  have ge := Rat.mul_le_mul_of_nonneg_left one (Rat.le_of_lt pos)
  have lt := Rat.mul_le_mul_of_nonneg_left size (Rat.le_of_lt pos)
  grind

theorem Failed.project (f : Failed q G) {t : Tree} (tree : Builds G t.vertices t.edges)
    (root : q.root ∈ t.vertices) {us ys : List Nat} (lab : Labeled q G us)
    (incl : us ⊆ t.vertices) (keep : ys ⊆ t.vertices) :
    ∃ z, Joins (change q G) (q.root :: ys) z ∧
      z.cost ≤ t.cost - reward * total q.h us + penalty q * ys.length := by
  by_cases empty : ys = []
  · subst ys
    refine ⟨⟨[q.root],[]⟩,⟨.start f.ok.1.1,List.Subset.refl _⟩,?_⟩
    have le := f.root_bound tree root lab incl
    change (0:Rat) ≤ _ + penalty q * 0
    rw [Rat.mul_zero,Rat.add_zero]
    exact (show ∀ a b : Rat, a ≤ b → 0 ≤ b-a by intros;grind) _ _ le
  obtain ⟨ws,fs,sh,sub,price⟩ := rooted tree root
  let M := Closure.mark (q.root :: ys)
  have hit : q.root :: ys ⊆ ws.filter M := by
    intro u hu
    exact List.mem_filter.mpr ⟨sub (List.cons_subset.mpr ⟨root,keep⟩ hu),Closure.mark_mem.mpr hu⟩
  have pos := List.ne_nil_of_mem (hit List.mem_cons_self)
  obtain ⟨pr⟩ := sh.project f pos
  obtain ⟨b,s,le⟩ := connect_spec (G := change q G) pr.sound.endpt pr.input pr.spans
  have len : ws.countP M ≤ ys.length + 1 := by
    rw [List.countP_eq_length_filter]
    exact length_subset (ys := q.root :: ys) (sh.nd.sublist List.filter_sublist)
      (fun _ h => Closure.mark_mem.mp (List.mem_filter.mp h).2)
  have extra : allowance q (ws.countP M) + 2*threshold q ≤ penalty q * ys.length :=
    fee_bound f.ok.1.pos _ _ (List.length_pos_iff.mpr empty) len
  have base := sh.due_le f.ok.1 sub price lab incl
  refine ⟨_,⟨b,List.Subset.trans hit s⟩,Rat.le_trans (Rat.le_trans le (pr.network_cost f)) ?_⟩
  exact (show ∀ a b c d e : Rat, a ≤ b → c+d ≤ e → a+c+d ≤ b+e by intros;grind)
    _ _ _ _ _ base extra

end KMST.Test
