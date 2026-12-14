import KMST.Test.Routes
import KMST.PrizeFlow.Expand

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.Test
open Growth

def connect (r : Nat) (es : List Edge) :=
  Metric.extendTree es.length es ⟨[r],[]⟩

variable {G : Graph} {vs us : List Nat} {es : List Edge} {u v : Nat} {r : Nat}

theorem connect_spec (root : r < G.n) (sub : es ⊆ G.oriented)
    (span : Metric.Spans [r] es us) :
    let t := connect r es
    Builds G t.vertices t.edges ∧ us ⊆ t.vertices ∧ t.cost ≤ total Edge.weight es := by
  obtain ⟨b,h,p⟩ := PrizeFlow.finish_tree es.length ⟨[r],[]⟩ (.start root) sub span (Nat.le_refl _)
  exact ⟨b,h,by simpa only [Tree.cost,total,Rat.zero_add] using p⟩

theorem route_price (conn : Connected G) (hu : u < G.n)
    (sub : es ⊆ G.oriented) (path : Route u v es) :
    Metric.distance G u v ≤ total Edge.weight es := by
  have span : Metric.Spans [u] es [u,v] := by
    intro S start closed w hw
    have same : S u = S v := by
      apply Classical.byContradiction
      intro no
      obtain ⟨e,he,ne⟩ := path S no
      exact ne (closed e he)
    have := start _ List.mem_cons_self
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    grind
  obtain ⟨b,h,p⟩ := connect_spec hu sub span
  exact Rat.le_trans (diameter conn b (h List.mem_cons_self)
    (h (List.mem_cons_of_mem _ List.mem_cons_self))) p

def shorten (G : Graph) (a : Arc) := Metric.path G a.child a.parent

theorem sum_routes {α : Type} (f : α → List Edge) (xs : List α) :
    total Edge.weight (xs.flatMap f) = total (fun x => total Edge.weight (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => rw [List.flatMap_cons,total_append,ih,total]

theorem compress (conn : Connected G) (tree : Builds G vs es)
    (hit : r ∈ us) (incl : us ⊆ vs) :
    ∃ ps ∈ pathChoices G us.length, Metric.Spans [r] ps.flatten us ∧
      total Edge.weight ps.flatten ≤ total Edge.weight es := by
  obtain ⟨v,ws,fs,fork,vp,ep⟩ := fork_of_builds tree
  obtain ⟨a⟩ := fork.compress (mark := Closure.mark us)
    ⟨_,vp.symm.subset (incl hit),Closure.mark_mem.mpr hit⟩
  have small : ws.countP (Closure.mark us) ≤ us.length := by
    rw [List.countP_eq_length_filter]
    exact length_subset ((vp.nodup_iff.mpr tree.distinct).sublist List.filter_sublist)
      (fun _ h => Closure.mark_mem.mp (List.mem_filter.mp h).2)
  have valid (x : Nat) (hx : x ∈ a.nodes) : x < G.n := tree.valid x (vp.subset (a.subset hx))
  have keep : us ⊆ a.nodes := fun _ h => a.keep _ (vp.symm.subset (incl h)) (Closure.mark_mem.mpr h)
  refine ⟨a.arcs.map (shorten G),words_iff.mpr ⟨?_,?_⟩,?_,?_⟩
  · intro p hp
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hp
    obtain ⟨l,h,_⟩ := a.valid c hc
    exact List.mem_flatMap.mpr ⟨_,List.mem_range.mpr (valid _ l),
      List.mem_map.mpr ⟨_,List.mem_range.mpr (valid _ h),rfl⟩⟩
  · rw [List.length_map]
    have := a.count
    have := a.size
    omega
  · intro S start closed x hx
    have same (c : Arc) (hc : c ∈ a.arcs) : S c.child = S c.parent := by
      obtain ⟨l,h,_⟩ := a.valid _ hc
      apply (Metric.shortest conn (valid _ l) (valid _ h)).1.agree S
      exact fun e he => closed e (List.mem_flatten.mpr
        ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,he⟩)
    have root : S r = true := start _ List.mem_cons_self
    have top : S a.top = true := by
      apply (show ∀ b : Bool, (b = false → False) → b = true by decide)
      intro neg
      obtain ⟨c,hc,yes,no⟩ := a.covers S neg ⟨_,keep hit,root⟩
      have := same _ hc;grind
    apply (show ∀ b : Bool, (b = false → False) → b = true by decide)
    intro neg
    obtain ⟨c,hc,yes,no⟩ := a.covers (outside S) (by simp [outside,top])
      ⟨_,keep hx,by simp [outside,neg]⟩
    simp [outside,same c hc] at yes no
    grind
  · have perm := ep.symm.trans a.disjoint
    have price := total_perm Edge.weight perm
    rw [total_append,total_append] at price
    have cover : a.arcs.flatMap Arc.route ⊆ G.oriented := fun _ h =>
      tree.in_graph (perm.symm.subset (List.mem_append_left _ (List.mem_append_right _ h)))
    have bound : total Edge.weight (a.arcs.flatMap (shorten G)) ≤
        total Edge.weight (a.arcs.flatMap Arc.route) := by
      rw [sum_routes,sum_routes]
      apply PrizeFlow.sum_le
      intro c hc
      obtain ⟨l,_,path⟩ := a.valid _ hc
      exact route_price conn (valid _ l)
        (fun _ h => cover (List.mem_flatMap.mpr ⟨_,hc,h⟩)) path
    have nn : 0 ≤ total Edge.weight a.stem := Tree.nonneg ⟨[],a.stem⟩
    have more : 0 ≤ total Edge.weight a.unused := Tree.nonneg ⟨[],a.unused⟩
    rw [← List.flatMap_def];grind

end KMST.Test
