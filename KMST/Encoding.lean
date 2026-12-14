import KMST.Graph

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Input length is the sum of the bit lengths of the natural numbers in
the graph encoding. Zero costs one bit. Length prefixes for individual
words change this measure by at most a constant factor. -/
namespace KMST

def bits : List Nat → Nat
  | [] => 0
  | x :: xs => x.log2 + 1 + bits xs

theorem length_le_bits (xs : List Nat) : xs.length ≤ bits xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih => rw [List.length_cons, bits]; omega

theorem word_bound {a : Nat} {xs : List Nat} (h : a ∈ xs) : a < 2 ^ bits xs := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [bits]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by omega))
    · exact Nat.lt_of_lt_of_le (ih h) (Nat.pow_le_pow_right (by decide) (by omega))

theorem encoding_length (G : Graph) (k : Nat) :
    (G.encode k).length = 3 + 4 * G.edges.length := by
  have aux (es : List Edge) : (es.flatMap Edge.encode).length = 4 * es.length := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have : e.encode.length = 4 := rfl
      omega
  simp only [Graph.encode, List.length_cons, aux]
  omega

theorem length_subset {xs ys : List Nat} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    obtain ⟨l, r, rfl⟩ := List.append_of_mem (sub (by simp : a ∈ a :: xs))
    have sub' : xs ⊆ l ++ r := by
      intro x hx
      have mem := sub (List.mem_cons_of_mem a hx)
      simp only [List.mem_append, List.mem_cons] at *
      grind
    have := ih tail sub'
    simp only [List.length_append, List.length_cons] at *
    omega

private theorem endpoints_cover {G : Graph} {vs : List Nat} {es : List Edge}
    (b : Builds G vs es) : ∃ r, vs ⊆ r :: G.oriented.map Edge.v := by
  induction b with
  | @start r _ => exact ⟨r, by simp⟩
  | @attach vs es e _ input _ _ ih =>
    obtain ⟨r, h⟩ := ih
    refine ⟨r, ?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, input, rfl⟩)
    · exact h hx

theorem vertices_le_bits {G : Graph} (conn : Connected G) (k : Nat) :
    G.n ≤ bits (G.encode k) := by
  obtain ⟨s, hs⟩ := conn
  obtain ⟨r, h⟩ := endpoints_cover hs.tree
  have hv := length_subset hs.tree.distinct h
  simp only [hs.quota, List.length_cons, List.length_map, Graph.oriented,
    List.length_append] at hv
  have hl := length_le_bits (G.encode k)
  rw [encoding_length] at hl
  omega

/-- The extrema used for cost guessing are derived from actual input words. -/
theorem edge_bounds {G : Graph} {e : Edge} (he : e ∈ G.oriented) (k : Nat) :
    let N := bits (G.encode k)
    e.weight ≤ ((2^N : Nat) : Rat) ∧
    (0 < e.weight → 1 ≤ e.weight * ((2^N : Nat) : Rat)) := by
  have inside (f : Edge) (hf : f ∈ G.edges) {x : Nat} (hx : x ∈ f.encode) :
      x ∈ G.encode k := by
    exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_flatMap.mpr ⟨f, hf, hx⟩)))
  have src : ∃ f ∈ G.edges, f.weight = e.weight := by
    rcases List.mem_append.mp he with h | h
    · exact ⟨e, h, rfl⟩
    · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp h
      exact ⟨f, hf, rfl⟩
  obtain ⟨f, hf, eq⟩ := src
  have hn := word_bound (inside f hf (x := f.weight.num.natAbs) (by simp [Edge.encode]))
  have hd := word_bound (inside f hf (x := f.weight.den) (by simp [Edge.encode]))
  rw [eq] at hn hd
  have en : e.weight * (e.weight.den : Rat) = e.weight.num.natAbs := by
    have heq := Rat.num_divInt_den e.weight
    rw [Rat.divInt_eq_div, Rat.intCast_natCast] at heq
    rw [← Rat.intCast_natCast e.weight.num.natAbs, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr e.nonneg)]
    have hden := Rat.natCast_pos.mpr e.weight.den_pos
    exact (congrArg (· * (e.weight.den : Rat)) heq.symm).trans (Rat.div_mul_cancel (by grind))
  have p := e.nonneg
  have hd1 := Rat.natCast_le_natCast.mpr (show 1 ≤ e.weight.den from e.weight.den_pos)
  have hw := Rat.mul_le_mul_of_nonneg_left hd1 p
  have hu := Rat.natCast_lt_natCast.mpr hn
  constructor
  · grind
  · intro hp
    have hpos := Rat.mul_pos hp (Rat.natCast_pos.mpr e.weight.den_pos)
    rw [en] at hpos
    have num := Rat.natCast_le_natCast.mpr (show 1 ≤ e.weight.num.natAbs from
      Rat.natCast_pos.mp hpos)
    have := Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr (Nat.le_of_lt hd)) p
    grind

end KMST
