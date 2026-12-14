import KMST.Boost.Dominance

namespace KMST.Boost.Sync
open Growth Flow Augment
set_option autoImplicit false

local instance : Tuning := numerical
variable {i j : Input} {t u t' u' T U : Trace} {v a b d : Rat} {ss zs : List Site}
  {A X : List Nat} {S P : Nat → Bool} {w : Nat} {c q : Site} {n m : Nat}

def union (ss : List Site) := fun w => ss.any (fun c => c.side w)

theorem union_closed (r : Burst j u zs a) (sub : ss ⊆ zs) :
    Closed j u (union ss) := by
  intro e he reach
  unfold union
  rw [Bool.eq_iff_iff,List.any_eq_true,List.any_eq_true]
  exact ⟨fun ⟨c,hc,hit⟩ => ⟨c,hc,(r.sealed r.pos (sub hc) _ he reach).symm.trans hit⟩,
    fun ⟨c,hc,hit⟩ => ⟨c,hc,(r.sealed r.pos (sub hc) _ he reach).trans hit⟩⟩

theorem complement {i : Input} (cl : Closed i t S) :
    Closed i t (fun w => !S w) := fun e he hit => by simp only [cl e he hit]

theorem inter (cl : Closed i t S) (cls : Closed i t P) :
    Closed i t (fun w => S w && P w) := fun e he hit => by simp only [cl e he hit,cls e he hit]

theorem Dominance.active (h : Dominance i j v t u) (p : Pairing i j v)
    (l : Burst i t ss d) (r : Burst j u zs a) (hc : c ∈ ss) (hit : c.side w = true) :
    ∃ q ∈ zs, q.side w = true := by
  have cl : Closed j u (union zs) := union_closed r (fun _ h => h)
  have ex : Dry j u (fun z => !union zs z) := by
    intro z hz no av
    have yes : union zs z = true := List.any_eq_true.mpr (r.cover z hz av)
    simp [yes] at no
  have dry := h.dry p (complement cl) ex
  have av := l.source l.pos hc
  have owner : union zs c.owner = true := by
    cases eq : union zs c.owner with
    | true => rfl
    | false => exact False.elim (dry _ (l.index _ hc) (by simp [eq]) av)
  apply List.any_eq_true.mp
  exact (l.joined _ hc _ (h.closed p cl) _ hit).trans owner

theorem Dominance.heights (h : Dominance i j v t u) (p : Pairing i j v)
    (l : Burst i t ss d) (r : Burst j u zs a) (w : Nat) :
    Growth.rate ss (contains w) ≤ Growth.rate zs (contains w) := by
  apply inject_rate (fun c _ => c.side w = true) l.distinct
  · intro c hc hit
    obtain ⟨q,hq,qw⟩ := h.active p l r hc hit
    exact ⟨_,hq,qw,hit⟩
  · exact fun _ hc _ hx _ => l.unique hc hx

theorem Dominance.compulsory (h : Dominance i j v t u) (p : Pairing i j v)
    (l : Burst i t ss d) (r : Burst j u zs a) :
    Growth.rate zs (meets j j.fixed) ≤ Growth.rate ss (meets i i.fixed) := by
  apply inject_rate (fun q c => q.side c.owner = true) r.distinct
  · intro q hq hit
    obtain ⟨nr,mem⟩ := Bool.and_eq_true_iff.mp hit
    have no : q.side i.root = false := by simpa [nonroot,p.root] using nr
    rw [p.fixed] at mem
    obtain ⟨z,hz,yes⟩ := List.any_eq_true.mp mem
    obtain ⟨c,hc,seen⟩ := l.cover z (p.valid hz) (.inl hz)
    have eq := l.joined c hc _ (h.closed p (r.sealed r.pos hq))
    have owner := (eq z seen).symm.trans yes
    have away : nonroot i c = true := by
      have ne : c.side i.root ≠ true := by
        intro root
        have := (eq i.root root).trans owner
        rw [no] at this;contradiction
      simp [nonroot,Bool.eq_false_iff.mpr ne]
    exact ⟨_,hc,Bool.and_eq_true_iff.mpr ⟨away,List.any_eq_true.mpr ⟨_,hz,seen⟩⟩,owner⟩
  · exact fun _ hq _ hw _ => r.unique hq hw

end KMST.Boost.Sync
