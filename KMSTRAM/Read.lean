import KMSTRAM.Repeat

set_option linter.unusedSectionVars false
variable [knobs : KMST.Tuning]

namespace KMST.RAM
open WordRAM
set_option autoImplicit false

def words : List Nat → Data
  | [] => .pair (.atom 0) (.atom 0)
  | x::xs => .pair (.atom (xs.length+1)) (.pair (.atom x) (words xs))

def consStep : Stmt :=
  .seq (dec 1)
    (.seq (.assign 3 (.load (.reg 1)))
      (.seq (pack 3 2 4)
        (.seq (.assign 5 (.bin .add (.load (.reg 2)) (.const 1))) (pack 5 4 2))))

def readWords : Stmt :=
  .seq (.assign 1 (.reg 0)) (.seq (pack 2 2 2) (.loop (.reg 1) consStep))

theorem read_det : readWords.NoRand :=
  ⟨trivial,pack_det _ _ _,trivial,trivial,pack_det _ _ _,trivial,pack_det _ _ _⟩

variable {s : State} {w n x : Nat} {xs : List Nat}

theorem words_length (xs : List Nat) : ∃ t, words xs = .pair (.atom xs.length) t := by
  cases xs <;> exact ⟨_,rfl⟩

theorem stored_length {r : Nat} (h : Holds s r (words xs)) :
    s.mem (s.regs r) = xs.length := by
  obtain ⟨t,eq⟩ := words_length xs
  rw [Holds,eq,Stores] at h
  exact h.2.1

theorem cons_run (counter : s.regs 1 = n+1) (val : s.mem n = x)
    (tail : Holds s 2 (words xs)) (room : s.regs 0 + 4 < 2^w)
    (count : n < 2^w) (len : xs.length + 1 < 2^w) :
    ∃ t, Run w consStep s t 50 ∧ Frame 1 s t 4 ∧ t.regs 1 = n ∧
      Holds t 2 (words (x::xs)) := by
  obtain ⟨first,fr,eq,rem⟩ := dec_run (w := w) (x := words xs) (by decide)
    (by omega) counter count
  let a := setR s 1 n
  let b := setR a 3 x
  have ev : (Expr.load (.reg 1)).eval w a = some x := by
    change some (s.mem (a.regs 1)) = _
    rw [show a.regs 1 = n from eq,val]
  have second : Run w (.assign 3 (.load (.reg 1))) a b 3 := Run.assign _ ev
  have keep : Frame 3 a b 0 := Frame.save a (by decide) _
  have v : Holds b 3 (.atom x) := save_holds (by decide) rfl
  have h : Holds b 2 (words xs) := keep.holds (by decide) (by decide) (rem tail)
  have small : a.regs 0 ≤ s.regs 0 := fr.size
  obtain ⟨c,third,g,pair⟩ := alloc (w := w) (j := 4) (by decide)
    (by have := keep.size;omega) v h
  have size := stored_length (g.holds (by decide) (by decide) h)
  let d := setR c 5 (xs.length+1)
  have add : (Expr.bin .add (.load (.reg 2)) (.const 1)).eval w c = some (xs.length+1) := by
    simp [Expr.eval,size,BinOp.eval,show 1 < 2^w by omega,len]
  have fourth : Run w (.assign 5 (.bin .add (.load (.reg 2)) (.const 1))) c d 5 :=
    Run.assign _ add
  have frame : Frame 5 c d 0 := Frame.save _ (by decide) _
  have length : Holds d 5 (.atom (xs.length+1)) := save_holds (by decide) rfl
  have mid : Frame 2 a d 2 :=
    ((keep.mono (by decide) (Nat.le_refl _)).trans (g.mono (by decide) (Nat.le_refl _))).trans
      (frame.mono (by decide) (Nat.le_refl _))
  obtain ⟨t,last,r,stored⟩ := alloc (w := w) (j := 2) (by decide)
    (by have := mid.size;omega) length (frame.holds (by decide) (by decide) pair)
  have rest := mid.trans r
  exact ⟨t,first.seq (second.seq (third.seq (fourth.seq last))),
    fr.trans (rest.mono (by decide) (Nat.le_refl _)),(rest.regs 1 (by decide) (by decide)).trans eq,
    stored⟩

theorem read_loop (idx : s.regs 1 = n) (sz : n ≤ xs.length)
    (raw : ∀ i (hi : i < n), s.mem i = xs[i]'(by omega))
    (free : xs.length ≤ s.regs 0) (room : s.regs 0 + 4*n < 2^w)
    (tail : Holds s 2 (words (xs.drop n))) :
    ∃ t, Run w (.loop (.reg 1) consStep) s t (52*n+2) ∧
      t.regs 0 ≤ s.regs 0 + 4*n ∧ Holds t 2 (words xs) := by
  induction n generalizing s with
  | zero =>
    have ev : (Expr.reg 1).eval w s = some 0 := congrArg some idx
    exact ⟨_,Run.done _ ev,Nat.le_refl _,by simpa using tail⟩
  | succ n ih =>
    have lt : n < xs.length := sz
    have len : (xs.drop (n+1)).length + 1 < 2^w := by rw [List.length_drop];omega
    obtain ⟨t,step,f,eq,stored⟩ := cons_run idx (raw n (Nat.lt_succ_self _)) tail
      (by omega) (by omega) len
    rw [List.getElem_cons_drop lt] at stored
    have hi := f.size
    have lo := f.grows
    have past (i : Nat) (hit : i < n) : t.mem i = xs[i]'(by omega) :=
      (f.mem i (by omega)).trans (raw i (by omega))
    obtain ⟨u,run,bound,res⟩ := ih eq (by omega) past (by omega) (by omega) stored
    have ev : (Expr.reg 1).eval w s = some (n+1) := congrArg some idx
    have bill : Run w (.loop (.reg 1) consStep) s u (1+50+(52*n+2)+1) :=
      Run.more ev (Nat.succ_ne_zero _) step run
    exact ⟨u,bill.mono (by omega),by omega,res⟩

def entry (xs : List Nat) : State :=
  ⟨initMem xs,fun i => [xs.length].getD i 0,0⟩

theorem read_run (xs : List Nat) (room : xs.length+2+4*xs.length < 2^w) :
    ∃ t, Run w readWords (entry xs) t (52*xs.length+23) ∧
      t.regs 0 ≤ xs.length+2+4*xs.length ∧ Holds t 2 (words xs) := by
  let s := entry xs
  let a := setR s 1 xs.length
  have first : Run w (.assign 1 (.reg 0)) s a 2 := Run.assign _ rfl
  have nil : Holds a 2 (.atom 0) := by
    change a.regs 2 = 0
    simp [a,setR];rfl
  have top : a.regs 0 = xs.length := by simp [a,setR];rfl
  obtain ⟨b,empty,f,h⟩ := alloc (w := w) (j := 2) (by decide) (by omega) nil nil
  have idx : b.regs 1 = xs.length :=
    (f.regs 1 (by decide) (by decide)).trans (by simp [a,setR])
  have raw (i : Nat) (hi : i < xs.length) : b.mem i = xs[i] := by
    rw [f.mem _ (by omega)]
    change xs.getD i 0 = _
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];rfl
  have := f.grows
  have := f.size
  obtain ⟨t,run,cap,endVal⟩ := read_loop (w := w) idx (Nat.le_refl _) raw
    (by omega) (by omega) (by rw [List.drop_length];exact h)
  exact ⟨t,(first.seq (empty.seq run)).mono (by omega),by omega,endVal⟩

end KMST.RAM
