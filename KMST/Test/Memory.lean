import KMST.Test.Links

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A state is a bounded list of the next complete blocks. Costs to
the fixed destination can be compared using a common start vertex,
because the first block determines the only start-dependent term. -/
namespace KMST.Test
open Growth

abbrev Chain := List Block

def ids (bs : Chain) := bs.flatMap Block.ids
def key (bs : Chain) := bs.take window
def fresh (a : Block) (bs : Chain) := a.ids.all (fun v => decide (v ∉ ids (key bs)))

def Relaxed (q : Scale) (G : Graph) : Chain → Prop
  | [] => True
  | a :: bs => a ∈ blocks q G ∧ fresh a bs = true ∧ Relaxed q G bs

def fare (q : Scale) (G : Graph) (y : Nat) : Chain → Nat → Rat
  | [], x => Metric.distance G x y
  | a :: bs, x => Metric.distance G x a.src + a.price q G + fare q G y bs a.dst

def keys (q : Scale) (G : Graph) := words (blocks q G) (min G.n window)

def reduce (q : Scale) (G : Graph) (y : Nat) (cs : List Chain) :=
  (keys q G).filterMap fun k =>
    least (fun bs => fare q G y bs 0) (cs.filter (fun bs => decide (key bs = k)))

def prepend (q : Scale) (G : Graph) (bs : Chain) :=
  bs :: ((blocks q G).filter (fun a => fresh a bs)).map (fun a => a :: bs)

def layers (q : Scale) (G : Graph) (y : Nat) : Nat → List Chain
  | 0 => [[]]
  | n+1 => reduce q G y ((layers q G y n).flatMap (prepend q G))

def bestRoute (q : Scale) (G : Graph) (x y : Nat) :=
  (least (fun bs => fare q G y bs x) (layers q G y G.n)).getD []

variable {q : Scale} {G : Graph} {a : Block} {bs cs : Chain} {x y n : Nat} {xs : List Chain}

theorem fresh_iff : fresh a bs = true ↔ ∀ u ∈ a.ids, u ∉ ids (key bs) := by
  simp [fresh]

theorem Relaxed.valid (r : Relaxed q G bs) : bs ⊆ blocks q G := by
  induction bs with
  | nil => simp
  | cons a bs ih =>
    rw [Relaxed] at r
    exact List.cons_subset.mpr ⟨r.1,ih r.2.2⟩

theorem key_mem (r : Relaxed q G bs) (size : bs.length ≤ G.n) : key bs ∈ keys q G := by
  exact words_iff.mpr ⟨List.Subset.trans (List.take_sublist _ _).subset r.valid,by
    rw [key,List.length_take];omega⟩

theorem key_cons (eq : key bs = key cs) (a : Block) : key (a :: bs) = key (a :: cs) := by
  have aux (k : Nat) (same : bs.take k = cs.take k) : (a :: bs).take k = (a :: cs).take k := by
    cases k with
    | zero => rfl
    | succ k =>
      have eq := congrArg (List.take k) same
      simp only [List.take_take,Nat.min_eq_left (Nat.le_succ _)] at eq
      rw [List.take_succ_cons,List.take_succ_cons,eq]
  exact aux _ eq

theorem fare_le (eq : key bs = key cs) (le : fare q G y bs 0 ≤ fare q G y cs 0) (x : Nat) :
    fare q G y bs x ≤ fare q G y cs x := by
  have hd : bs.head? = cs.head? := by
    have aux (k : Nat) (same : bs.take (k+1) = cs.take (k+1)) : bs.head? = cs.head? := by
      cases bs <;> cases cs <;> simp_all only [List.take_nil,List.take_succ_cons,List.cons.injEq,
        List.head?_cons,List.head?_nil] <;> grind
    have one : window - 1 + 1 = window := by have : 2 ≤ window := shifts_ge;omega
    exact aux (window-1) (by rw [one];exact eq)
  cases bs <;> cases cs <;> simp only [List.head?_cons,List.head?_nil,Option.some.injEq] at hd
  · exact Rat.le_refl
  · contradiction
  · contradiction
  · cases hd
    rw [fare,fare] at le ⊢
    grind

theorem reduce_sub : reduce q G y xs ⊆ xs := by
  intro b hb
  obtain ⟨k,_,sel⟩ := List.mem_filterMap.mp hb
  exact (List.mem_filter.mp (least_some sel).1).1

theorem reduce_le (r : Relaxed q G bs) (size : bs.length ≤ G.n) (h : bs ∈ xs) (y : Nat) :
    ∃ cs ∈ reduce q G y xs, key cs = key bs ∧ ∀ x, fare q G y cs x ≤ fare q G y bs x := by
  have mem : bs ∈ xs.filter (fun z => decide (key z = key bs)) :=
    List.mem_filter.mpr ⟨h,by simp⟩
  obtain ⟨cs,hit,le⟩ := has_least (fun z => fare q G y z 0) mem
  have eq : key cs = key bs := of_decide_eq_true (List.mem_filter.mp (least_some hit).1).2
  exact ⟨cs,List.mem_filterMap.mpr ⟨_,key_mem r size,hit⟩,eq,fare_le eq le⟩

theorem prep_sound (r : Relaxed q G bs) (size : bs.length ≤ n) (mem : cs ∈ prepend q G bs) :
    Relaxed q G cs ∧ cs.length ≤ n+1 := by
  rcases List.mem_cons.mp mem with rfl|step
  · exact ⟨r,Nat.le.step size⟩
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp step
  obtain ⟨ha,yes⟩ := List.mem_filter.mp h
  rw [Relaxed]
  exact ⟨⟨ha,yes,r⟩,Nat.succ_le_succ size⟩

theorem layer_sound (h : bs ∈ layers q G y n) : Relaxed q G bs ∧ bs.length ≤ n := by
  induction n generalizing bs with
  | zero =>
    obtain rfl := List.mem_singleton.mp h
    exact ⟨trivial,Nat.le_refl _⟩
  | succ n ih =>
    rw [layers] at h
    obtain ⟨cs,hc,mem⟩ := List.mem_flatMap.mp (reduce_sub h)
    exact prep_sound (ih hc).1 (ih hc).2 mem

theorem layer_best (r : Relaxed q G bs) (small : bs.length ≤ n) (size : n ≤ G.n) (y : Nat) :
    ∃ cs ∈ layers q G y n, key cs = key bs ∧ ∀ x, fare q G y cs x ≤ fare q G y bs x := by
  induction n generalizing bs with
  | zero =>
    have nil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero small)
    subst bs
    exact ⟨[],List.mem_cons_self,rfl,fun _ => Rat.le_refl⟩
  | succ n ih =>
    rw [layers]
    cases bs with
    | nil =>
      obtain ⟨cs,hc,eq,le⟩ := ih (bs := []) trivial (Nat.zero_le _) (by omega)
      obtain ⟨ok,len⟩ := layer_sound hc
      have mem : cs ∈ (layers q G y n).flatMap (prepend q G) := List.mem_flatMap.mpr ⟨cs,hc,List.mem_cons_self⟩
      obtain ⟨ds,hd,same,best⟩ := reduce_le ok (by omega) mem y
      exact ⟨ds,hd,same.trans eq,fun x => Rat.le_trans (best x) (le x)⟩
    | cons a bs =>
      rw [Relaxed] at r
      obtain ⟨cs,hc,eq,le⟩ := ih r.2.2 (Nat.le_of_succ_le_succ small) (by omega)
      obtain ⟨ok,len⟩ := layer_sound hc
      have fresh' : fresh a cs = true := by rw [fresh,eq];exact r.2.1
      have valid : Relaxed q G (a :: cs) := by rw [Relaxed];exact ⟨r.1,fresh',ok⟩
      have mem : a :: cs ∈ (layers q G y n).flatMap (prepend q G) :=
        List.mem_flatMap.mpr ⟨cs,hc,List.mem_cons_of_mem _
          (List.mem_map.mpr ⟨a,List.mem_filter.mpr ⟨r.1,fresh'⟩,rfl⟩)⟩
      obtain ⟨ds,hd,same,best⟩ := reduce_le valid (by simp;omega) mem y
      refine ⟨ds,hd,same.trans (key_cons eq a),fun x => Rat.le_trans (best x) ?_⟩
      rw [fare,fare]
      have := le a.dst
      grind

theorem best_spec (q : Scale) (G : Graph) (x y : Nat) :
    let rs := bestRoute q G x y
    Relaxed q G rs ∧ rs.length ≤ G.n ∧
      ∀ bs, Relaxed q G bs → bs.length ≤ G.n → fare q G y rs x ≤ fare q G y bs x := by
  obtain ⟨_,hc,_⟩ := layer_best (q := q) (bs := []) (G := G) trivial (Nat.zero_le _) (Nat.le_refl _) y
  obtain ⟨rs,sel,_⟩ := has_least (fun bs => fare q G y bs x) hc
  rw [bestRoute,sel,Option.getD_some]
  obtain ⟨mem,best⟩ := least_some sel
  obtain ⟨ok,len⟩ := layer_sound mem
  refine ⟨ok,len,?_⟩
  intro bs r small
  obtain ⟨cs,h,_,le⟩ := layer_best r small (Nat.le_refl _) y
  exact Rat.le_trans (best _ h) (le x)

end KMST.Test
