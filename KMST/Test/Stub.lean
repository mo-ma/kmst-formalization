import KMST.Test.Change

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! A connected partial block touches the root of a subtree and
an optional second endpoint. Its assigned labels are disjoint from
the labels of other partial blocks. -/
namespace KMST.Test
open Growth

structure Stub where
  tip : Nat
  labels : List Nat
  edges : List Edge

def Stub.weight (q : Scale) (p : Stub) := total q.h p.labels
def Stub.net (q : Scale) (p : Stub) := adjusted q p.labels p.edges

structure Sound (q : Scale) (G : Graph) (v : Nat) (p : Stub) : Prop where
  root : v < G.n
  tip : p.tip < G.n
  good : Labeled q G p.labels
  input : p.edges ⊆ G.oriented
  span : Metric.Spans [v] p.edges (p.tip :: p.labels)

def blank (v : Nat) : Stub := ⟨v,[],[]⟩

def combine (e : Edge) (a b : Stub) (t : Nat) : Stub :=
  ⟨t,a.labels ++ b.labels,e :: (a.edges ++ b.edges)⟩

variable {G : Graph} {q : Scale} {a b : Stub} {v t : Nat} {e : Edge}
  {xs ys as bs : List Nat}

theorem blank_ok (q : Scale) (hv : v < G.n) : Sound q G v (blank v) :=
  ⟨hv,hv,⟨by simp [blank],by simp [blank]⟩,by simp [blank],fun _ h _ => h⟩

theorem blank_net (v : Nat) (q : Scale) : (blank v).net q = 0 := by
  change (0:Rat) - reward * 0 = 0
  grind

theorem nd_union (nd : (xs ++ ys).Nodup) (h : as.Nodup) (k : bs.Nodup)
    (a : as ⊆ xs) (b : bs ⊆ ys) : (as ++ bs).Nodup :=
  List.nodup_append.mpr ⟨h,k,fun u hu v hv => (List.nodup_append.mp nd).2.2 u (a hu) v (b hv)⟩

theorem Sound.combine (l : Sound q G e.u a) (r : Sound q G e.v b)
    (he : e ∈ G.oriented) (tip : t = a.tip ∨ t = b.tip ∨ t = e.u)
    (nd : (a.labels ++ b.labels).Nodup) : Sound q G e.u (Test.combine e a b t) := by
  refine ⟨l.root,?_,⟨nd,?_⟩,List.cons_subset.mpr ⟨he,?_⟩,?_⟩
  · change t < G.n
    have := l.tip;have := r.tip;have := l.root;grind
  · intro u hu
    rcases List.mem_append.mp hu with hu|hu
    · exact l.good.mem _ hu
    · exact r.good.mem _ hu
  · intro f hf
    rcases List.mem_append.mp hf with hf|hf
    · exact l.input hf
    · exact r.input hf
  · intro S start closed u hu
    have cross := closed _ List.mem_cons_self
    have yes := start _ List.mem_cons_self
    have left := l.span S start (fun _ h =>
      closed _ (List.mem_cons_of_mem _ (List.mem_append_left _ h)))
    have right := r.span S (by simp [← cross,yes]) (fun _ h =>
      closed _ (List.mem_cons_of_mem _ (List.mem_append_right _ h)))
    rcases List.mem_cons.mp hu with eq|mem
    · change u = t at eq
      rcases tip with ha|hb|he
      · exact left _ (List.mem_cons.mpr (.inl (eq.trans ha)))
      · exact right _ (List.mem_cons.mpr (.inl (eq.trans hb)))
      · exact (congrArg S (eq.trans he)).trans yes
    rcases List.mem_append.mp mem with hl|hr
    · exact left _ (List.mem_cons_of_mem _ hl)
    · exact right _ (List.mem_cons_of_mem _ hr)

theorem combine_price (q : Scale) (e : Edge) (a b : Stub) (t : Nat) :
    (combine e a b t).net q = e.weight + a.net q + b.net q := by
  simp only [Stub.net,adjusted,combine,total,total_append];grind

theorem combine_weight (q : Scale) (e : Edge) (a b : Stub) (t : Nat) :
    (combine e a b t).weight q = a.weight q + b.weight q :=
  total_append _ _ _

private theorem paid_le {a b c s : Rat} (h : a ≤ b) (p : 2*s ≤ a - c) (l : 0 < s) :
    0 ≤ b - c := by grind

private theorem cost_le {a b c : Rat} (h : a ≤ b) (p : c ≤ a) : 0 ≤ b - c := by grind

theorem Sound.drop (sound : Sound q G v a) (f : Failed q G)
    (lo : threshold q ≤ a.weight q) (hi : a.weight q ≤ 2*threshold q) :
    0 ≤ a.net q := by
  obtain ⟨b,cover,le⟩ := connect_spec sound.root sound.input sound.span
  have paid := f.no.full f.ok sound.good lo hi (t := connect v a.edges)
    ⟨b,fun _ hu => cover (List.mem_cons_of_mem _ hu)⟩
  exact paid_le le paid f.ok.1.2.2.1

theorem Sound.rooted (sound : Sound q G q.root a) (f : Failed q G)
    (hi : a.weight q ≤ 2*threshold q) : 0 ≤ a.net q := by
  have span : Metric.Spans [q.root] a.edges (q.root :: a.labels) := by
    intro S start closed v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact start _ List.mem_cons_self
    · exact sound.span S start closed _ (List.mem_cons_of_mem _ hv)
  obtain ⟨b,cover,le⟩ := connect_spec sound.root sound.input span
  have paid := f.no.rooted f.ok.1 sound.good (f.ok.2 _ sound.good hi)
    (t := connect q.root a.edges) ⟨b,cover⟩
  exact cost_le le paid

end KMST.Test
