import KMST.PrizeFlow.Span

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth

def idle (i : Input) (s : Cash) : List Site :=
  (i.vertices.filter (fun v => decide (s.color v ∉ team i s))).map (cell s)
def permissions (i : Input) (p : Population) := p.bands.flatMap fun x => idle i x.part
def trim (i : Input) (p : Population) :=
  (peel (permissions i p) [i.root] i.G.n (frameTree i p)).1
def mask (s : Cash) (a : Nat) := fun u => s.color u == a

variable {i : Input} {p : Population} {a : Budget} {x : Band}
  {t : Tree} {s : Cash} {G : Graph} {c : Site}

theorem Record.pruning (h : Record i a p) (done : Complete i a.cash) :
    Pruning h.graph (permissions i p) [i.root] (frameTree i p) (trim i p) :=
  (peel_spec _ (h.tree done) (by simp [frameTree,Input.vertices,i.validRoot])
    (Nat.le_of_eq List.length_range) (by simp)).1

theorem Record.retained (h : Record i a p) (done : Complete i a.cash)
    (hx : x ∈ p.bands) (u : Nat) : Growth.Joined (trim i p) (mask x.part u) := by
  have ok := h.pruning done
  by_cases pos : 0 < (trim i p).vertices.countP (mask x.part u)
  · obtain ⟨v,hv,yes⟩ := List.countP_pos_iff.mp pos
    have eq : x.part.color v = u := eq_of_beq yes
    rw [← eq]
    exact intersection (h.tree done) ok.tree ok.vertices ok.edges (h.joined done hx (ok.vertices.subset hv))
  · unfold Growth.Joined;omega

theorem idle_safe (reg : Regular i s) (hc : c ∈ idle i s) : c.side i.root = false := by
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hc
  have out : s.color v ∉ team i s := of_decide_eq_true (List.mem_filter.mp hv).2
  have ne : i.root ≠ s.color v := by intro he;apply out;rw [← he];exact List.mem_cons_self
  simp [cell,reg.rooted,ne]

theorem Record.idle_term (h : Record i a p) (done : Complete i a.cash)
    (hx : x ∈ p.bands) (reg : Regular i x.part) (u : Nat) (out : u ∉ team i x.part) :
    0 ≤ imbalanceAt (trim i p) (mask x.part u) := by
  let t := trim i p
  let S := mask x.part u
  have ok := h.pruning done
  have eq := degree_identity ok.tree (h.retained done hx u)
  cases hit : t.vertices.any S with
  | false =>
    rw [hit] at eq
    have := Rat.natCast_nonneg (a := degree (mask x.part u) (trim i p).edges)
    simp only [bit,Bool.false_eq_true,if_false] at eq
    grind
  | true =>
    obtain ⟨v,hv,yes⟩ := List.any_eq_true.mp hit
    have val : x.part.color v = u := eq_of_beq yes
    have hc : cell x.part v ∈ idle i x.part := List.mem_map.mpr
      ⟨v,List.mem_filter.mpr ⟨ok.vertices.subset hv,decide_eq_true (val ▸ out)⟩,rfl⟩
    have safe := idle_safe reg hc
    have twice : 2 ≤ degree (cell x.part v).side t.edges := by
      have pos : 0 < boundary (cell x.part v) t.edges := by
        apply boundary_pos.mpr
        apply Classical.byContradiction
        intro no
        have same := ok.tree.joined _ (fun e he =>
          Classical.byContradiction (fun ne => no ⟨e,he,ne⟩)) v hv i.root (ok.keep List.mem_cons_self)
        rw [show (cell x.part v).side v = true from (cell x.part v).own,safe] at same
        contradiction
      have ne : boundary (cell x.part v) t.edges ≠ 1 := fun one =>
        ok.done _ (List.mem_flatMap.mpr ⟨_,hx,hc⟩)
          (removable_iff.mpr ⟨by simpa using safe,one⟩)
      change 2 ≤ boundary (cell x.part v) t.edges
      omega
    have le : 2 ≤ degree (mask x.part u) (trim i p).edges := by rw [← val];exact twice
    rw [hit] at eq
    simp only [bit,if_true] at eq
    have := Rat.natCast_le_natCast.mpr le
    grind

theorem degree_rate (reg : Regular i s) (tree : Unordered G t) (root : i.root ∈ t.vertices)
    (joined : ∀ u, Growth.Joined t (mask s u)) :
    degreeRate (group i s) t.edges =
      total (fun u => imbalanceAt t (mask s u)) (team i s) +
        2 * (1 + rate (group i s) (meets i t.vertices)) := by
  let val := fun v => bit (meets i t.vertices (cell s v))
  have sum : total (fun u => (boundary (cell s u) t.edges : Rat)) (team i s) =
      total (fun u => imbalanceAt t (mask s u) + 2 * bit (t.vertices.any (cell s u).side)) (team i s) := by
    apply total_congr
    intro u hu
    change (degree (mask s (s.color u)) t.edges : Rat) = _ + 2 * bit (t.vertices.any (mask s (s.color u)))
    rw [(reg.team_mem hu).2]
    exact degree_identity tree (joined _)
  have rt : t.vertices.any (cell s i.root).side = true :=
    List.any_eq_true.mpr ⟨_,root,(cell s i.root).own⟩
  have rest : total (fun u => bit (t.vertices.any (cell s u).side)) (paying i s) =
      total val (paying i s) := by
    apply total_congr
    intro u hu
    have eq := (reg.team_mem (List.mem_cons_of_mem i.root hu)).2
    have ne : i.root ≠ u := fun he => (List.nodup_cons.mp reg.team_nd).1 (he ▸ hu)
    have off : (i.root == u) = false := by simp [ne]
    simp [val,meets,nonroot,cell,reg.rooted,eq,off]
  have zero : val i.root = 0 := by simp [val,bit,meets,nonroot,cell]
  rw [degreeRate,group,total_map,sum,total_add,total_mul,rate,total_map]
  change _ + 2 * total _ (team i s) = _ + 2 * (1 + total val (team i s))
  simp only [team,total,rt,rest,zero,Rat.zero_add]
  rfl

theorem Record.degree (h : Record i a p) (done : Complete i a.cash)
    (hx : x ∈ p.bands) (reg : Regular i x.part) :
    degreeRate (group i x.part) (trim i p).edges ≤
      2 * rate (group i x.part) (meets i (trim i p).vertices) := by
  have ok := h.pruning done
  have sub := subset_total (f := fun u => imbalanceAt (trim i p) (mask x.part u))
    reg.team_nd (show i.vertices.Nodup from List.nodup_range) reg.team_self.sub
    (fun u _ out => h.idle_term done hx reg u out)
  have sum : total (fun u => imbalanceAt (trim i p) (mask x.part u)) i.vertices = -2 :=
    tree_sum ok.tree List.nodup_range x.part.color
      (fun _ hv => reg.index _ (ok.vertices.subset hv))
  rw [sum] at sub
  rw [degree_rate reg ok.tree (ok.keep List.mem_cons_self) (h.retained done hx)]
  grind

end KMST.PrizeFlow
