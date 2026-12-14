import KMSTRAM.Form

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

/-! Encodings may depend on the input, for example the range of a
finite table representing a component labeling or a cut. -/
namespace KMST.RAM
set_option autoImplicit false

variable {ι α β : Type} {src : ι → List Nat} {x : ι → Data}
  {xs ys : ι → List α} {a : ι → α} {e : ι → α → Data}

theorem row_map (d : β → Data) (f : α → β) (l : List α) :
    row d (l.map f) = row (fun a => d (f a)) l := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons,row,row,List.length_map,ih]

theorem Fast.asData (h : Fast src x (fun i => row (e i) (xs i))) :
    Fast src x (fun i => row _root_.id ((xs i).map (e i))) :=
  h.congr (fun i => (row_map _root_.id (e i) (xs i)).symm)

theorem Fast.dlength (h : Fast src x (fun i => row (e i) (xs i))) :
    Fast src x (fun i => .atom (xs i).length) := h.asData.length.congr (by simp)

theorem Fast.dlen (h : Fast src x (fun i => row (e i) (xs i))) (s : Space src x) :
    Bound src (fun i => (xs i).length) := (h.asData.len s).mono (by simp)

theorem Fast.dcons (v : Fast src x (fun i => e i (a i)))
    (h : Fast src x (fun i => row (e i) (xs i))) (len : Bound src (fun i => (xs i).length)) :
    Fast src x (fun i => row (e i) (a i :: xs i)) := by
  simp only [row]
  exact (h.dlength.succ len).pair (v.pair h)

theorem Fast.duncons (h : Fast src x (fun i => row (e i) (a i :: xs i))) :
    Fast src x (fun i => .pair (e i (a i)) (row (e i) (xs i))) := by
  simp only [row] at h
  exact h.snd

theorem Fast.dsuffix (h : Fast src x (fun i => row (e i) (xs i)))
    (cap : Bound src (fun i => (xs i).length))
    (f : ι → List α → Data) (nil : Fast src x (fun i => f i []))
    (step : Fast (fun j : Slots xs => src j.1)
      (fun j => .pair (x j.1) (.pair (row (e j.1) (item xs j :: after xs j)) (f j.1 (after xs j))))
      (fun j => f j.1 (item xs j :: after xs j))) :
    Fast src x (fun i => f i (xs i)) := by
  let s i k := Data.pair (x i) (row (e i) ((xs i).drop k))
  let t i k := f i ((xs i).drop k)
  have run := h.dlength.recurse cap s t
    (by simpa [s] using (Fast.id src x).pair h)
    (by
      have arg := Fast.id (fun j : Slots xs => src j.1) (fun j => s j.1 j.2.val)
      unfold s at arg
      have view := arg.snd.congr (z := fun j => row (e j.1) (item xs j :: after xs j))
        (fun j => congrArg (row (e j.1)) (at_slot xs j).symm)
      exact arg.fst.pair view.duncons.snd)
    (by
      have arg := Fast.id src (fun i => s i (xs i).length)
      exact (arg.fst.comp nil).congr (by intro i;simp [t]))
    (by
      have arg := Fast.id (fun j : Slots xs => src j.1)
        (fun j => Data.pair (s j.1 j.2.val) (t j.1 (j.2.val+1)))
      have view := arg.fst.snd.congr (z := fun j => row (e j.1) (item xs j :: after xs j))
        (fun j => congrArg (row (e j.1)) (at_slot xs j).symm)
      exact ((arg.fst.fst.pair (view.pair arg.snd)).comp step).congr
        (fun j => congrArg (f j.1) (at_slot xs j)))
  exact run.congr (by intro i;simp [t])

theorem Fast.dmap (h : Fast src x (fun i => row (e i) (xs i)))
    (len : Bound src (fun i => (xs i).length)) (d : ι → β → Data) (f : ι → α → β)
    (step : Fast (fun j : Slots xs => src j.1)
      (fun j => .pair (x j.1) (e j.1 (item xs j))) (fun j => d j.1 (f j.1 (item xs j)))) :
    Fast src x (fun i => row (d i) ((xs i).map (f i))) := by
  refine h.dsuffix len (fun i l => row (d i) (l.map (f i)))
    (Fast.fixed _ _ (.pair (.atom 0) (.atom 0))) ?_
  have env := Fast.id (fun j : Slots xs => src j.1) (fun j => .pair (x j.1)
    (.pair (row (e j.1) (item xs j :: after xs j)) (row (d j.1) ((after xs j).map (f j.1)))))
  have head := (env.fst.pair env.snd.fst.duncons.fst).comp step
  exact Fast.dcons (e := fun j : Slots xs => d j.1)
    (a := fun j => f j.1 (item xs j)) head env.snd.snd (len.after.mono (by simp))

theorem Fast.dappend (l : Fast src x (fun i => row (e i) (xs i)))
    (r : Fast src x (fun i => row (e i) (ys i))) (s : Space src x) :
    Fast src x (fun i => row (e i) (xs i ++ ys i)) := by
  have join := l.asData.append (l.asData.len s) r.asData (r.asData.len s)
  refine join.congr ?_
  intro i
  rw [← List.map_append,row_map]
  rfl

theorem Fast.dslots (h : Fast src x (fun i => row (e i) (xs i))) (s : Space src x) :
    Space (fun j : Slots xs => src j.1) (fun j => .pair (x j.1) (e j.1 (item xs j))) := by
  let d (i : ι) (u : α) := Data.pair (x i) (e i u)
  have all := h.dmap (h.dlen s) d (fun _ => _root_.id) (Fast.id _ _)
  have vals := (all.space s).pull (fun j : Slots xs => j.1)
  refine vals.reach ?_
  intro j p a val
  exact stored_member (v := item xs j) val (List.mem_map.mpr ⟨_,item_mem xs j,rfl⟩)

theorem Fast.dtotal (h : Fast src x (fun i => row (e i) (xs i))) (s : Space src x)
    (f : ι → α → Rat)
    (step : Fast (fun j : Slots xs => src j.1)
      (fun j => .pair (x j.1) (e j.1 (item xs j))) (fun j => fraction (f j.1 (item xs j)))) :
    Fraction src x (fun i => KMST.total (f i) (xs i)) :=
  ((h.dmap (h.dlen s) (fun _ => fraction) f step).sum s).congr (fun _ => total_map _ _)

theorem Foot.dlist (cap : Bound src (fun i => (xs i).length))
    (children : Foot (fun j : Slots xs => src j.1) (fun j => e j.1 (item xs j))) :
    Foot src (fun i => row (e i) (xs i)) := by
  obtain ⟨p,hp,le⟩ := children
  have sz : Bound src (fun i => p (bits (src i))) := ⟨p,hp,fun _ => Nat.le_refl _⟩
  apply (((sz.add (.const _ 4)).mul cap).add (.const _ 2)).mono
  intro i
  apply row_size
  intro a ha
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem ha
  exact le ⟨i,⟨k,hk⟩⟩

end KMST.RAM
