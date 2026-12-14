import KMST.PrizeFlow.Record

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning] [prices : KMST.PrizeFlow.PrizeScale]

namespace KMST.PrizeFlow
open Growth

def pile (p : Population) := p.edges ++ links p.deals
def frameTree (i : Input) (p : Population) : Tree :=
  ⟨i.vertices,(scan i (pile p)).2⟩

variable {i : Input} {p : Population} {a : Budget}

theorem Record.valid (h : Record i a p) : Within i (pile p) := by
  intro e he
  rcases List.mem_append.mp he with he|he
  · exact valid_pair (h.tight _ he).1
  obtain ⟨o,ho,he⟩ := List.mem_flatMap.mp he
  exact within_star (h.good _ ho).1 e he

def Record.graph (h : Record i a p) : Graph where
  n := i.G.n
  edges := pile p
  endpoints := by
    intro e he
    have ok := h.valid _ he
    exact ⟨List.mem_range.mp (ok List.mem_cons_self),
      List.mem_range.mp (ok (List.mem_cons_of_mem _ List.mem_cons_self))⟩

theorem Record.tree (h : Record i a p) (done : Complete i a.cash) :
    Unordered h.graph (frameTree i p) := by
  let s := (scan i (pile p)).1
  let es := (scan i (pile p)).2
  have ok : Scanned i (pile p) s es := scan_spec h.valid
  have sub : es ⊆ h.graph.oriented := fun _ he => List.mem_append_left _ (ok.sub he)
  have span : Metric.Spans [i.root] es i.vertices := by
    intro f hr closed v hv
    have eq := h.generated.same ok.all _ _ ((done v hv).trans
      (done i.root (List.mem_range.mpr i.validRoot)).symm)
    exact ((ok.forest f).mpr closed _ _ eq).trans (hr _ List.mem_cons_self)
  have pos : 0 < i.G.n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.validRoot
  obtain ⟨ft,rest,perm⟩ := Metric.extract_spec pos (show i.root < h.graph.n from i.validRoot)
    sub span (show i.vertices.Nodup from List.nodup_range) (Nat.le_of_eq List.length_range.symm)
  have mem : i.root ∈ labels i s := List.mem_filter.mpr
    ⟨List.mem_range.mpr i.validRoot,decide_eq_true ok.reg.rooted⟩
  have bound := Nat.add_le_add_right (List.length_pos_of_mem mem) es.length
  have le := Nat.le_trans bound ok.size
  have len := (perm Rat Edge.weight (fun _ => rfl)).length_eq
  simp only [List.length_map,List.length_append] at len
  have cnt := ft.tree.count
  have quota := ft.quota
  have nil : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
  rw [nil,List.append_nil] at perm
  refine ⟨List.nodup_range,fun _ hv => List.mem_range.mp hv,sub,?_,?_,?_⟩
  · intro e he
    obtain ⟨hu,hv⟩ := Graph.oriented_bounds (sub he)
    exact ⟨List.mem_range.mpr hu,List.mem_range.mpr hv⟩
  · let t := Metric.extract i.G.n i.root es
    have verts : t.vertices.Perm i.vertices := by
      apply List.perm_iff_count.mpr
      intro v
      have nd : i.vertices.Nodup := List.nodup_range
      have eq : v ∈ t.vertices ↔ v ∈ i.vertices :=
        ⟨fun hv => List.mem_range.mpr (ft.tree.valid _ hv),fun hv => ft.spans (List.mem_range.mp hv)⟩
      simp only [(show t.vertices.Nodup from ft.tree.distinct).count,nd.count,eq]
    intro S hn
    change 0 < i.vertices.countP S at hn
    change es.countP (internal S) < i.vertices.countP S
    rw [← verts.countP_eq S] at hn ⊢
    have pf := perm Bool (internal S) (fun _ => Bool.and_comm _ _)
    have eq := pf.countP_eq id
    simp only [List.countP_map,Function.id_comp] at eq
    rw [eq]
    exact sparse_builds ft.tree S hn
  · change es.length + 1 = (List.range i.G.n).length
    rw [List.length_range];omega

theorem Record.prefix_scan (h : Record i a p) {x : Band} (hx : x ∈ p.bands) :
    ∃ es, es ⊆ (frameTree i p).edges ∧ Generates x.part es ∧
      ∀ e ∈ (frameTree i p).edges, 0 < e.weight → x.part.color e.u = x.part.color e.v →
        x.original.color e.u = x.original.color e.v := by
  obtain ⟨later,past,eq,gen,prior⟩ := h.snap x hx
  let earlier := past ++ links p.deals
  have all : pile p = later ++ earlier := by rw [pile,eq,List.append_assoc]
  have valid : Within i (later ++ earlier) := all ▸ h.valid
  have ok := scan_spec (i := i) (es := earlier) (fun _ he => valid _ (List.mem_append_right _ he))
  obtain ⟨sub,_,incl⟩ := scan_ext valid
  rw [frameTree,all]
  refine ⟨_,sub,fun f => (gen f).trans ((ok.all f).symm.trans (ok.forest f)),?_⟩
  intro e he pos same
  have mem := ok.sub (incl _ he (gen.same ok.all _ _ same))
  rcases List.mem_append.mp mem with early|ln
  · exact prior _ early
  obtain ⟨o,_,he⟩ := List.mem_flatMap.mp ln
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
  exact False.elim ((by decide : ¬ (0:Rat) < 0) pos)

theorem Record.joined (h : Record i a p) (done : Complete i a.cash)
    {x : Band} (hx : x ∈ p.bands) {v : Nat} (hv : v ∈ i.vertices) :
    Growth.Joined (frameTree i p) (cell x.part v).side := by
  obtain ⟨es,sub,gen,_⟩ := h.prefix_scan hx
  have tree := h.tree done
  apply joined_of_span (show v < h.graph.n from List.mem_range.mp hv) tree.input tree.distinct
  intro f root closed u hu
  let g := fun w => if x.part.color w = x.part.color v then f w else false
  have fixed : Flat es g := by
    intro e he
    have eq := gen.edge he
    by_cases hit : x.part.color e.v = x.part.color v
    · have mem : e ∈ (frameTree i p).edges.filter (internal (cell x.part v).side) := List.mem_filter.mpr
        ⟨sub he,by simp [internal,cell,eq,hit]⟩
      simp only [g,eq,hit,if_true,closed e mem]
    · simp [g,eq,hit]
  have eq : x.part.color u = x.part.color v := eq_of_beq (List.mem_filter.mp hu).2
  simpa [g,eq,root _ List.mem_cons_self] using (gen g).mpr fixed u v eq

end KMST.PrizeFlow
