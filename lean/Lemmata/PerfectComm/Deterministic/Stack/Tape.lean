module

public import Lemmata.PerfectComm.Deterministic.Stack.Execute

@[expose] public section

/-! A standard two-way infinite tape with its head at relative
coordinate zero. The alphabet contains two bits and a blank. -/

namespace Lemmata.PerfectComm.StabGen.Turing
open StabGen.Stack

abbrev Symbol := Option Bool
abbrev Tape := ℤ → Symbol

inductive Move where
  | left
  | stay
  | right
deriving DecidableEq, Repr

def Tape.write (t : Tape) (b : Symbol) : Tape := fun i => if i = 0 then b else t i

def Tape.shift (t : Tape) : Move → Tape
  | .left => fun i => t (i-1)
  | .stay => t
  | .right => fun i => t (i+1)

def Tape.act (t : Tape) (b : Symbol) (m : Move) : Tape := (t.write b).shift m

theorem Tape.same (t : Tape) : t.write (t 0) = t := by
  funext i
  simp [write]
  rintro rfl
  rfl

@[simp] theorem Tape.idle (t : Tape) : t.act (t 0) .stay = t := t.same

def contents (w : Bits) : Tape := fun i => if i < 0 then none else w[i.toNat]?

@[simp] theorem contents_head (w : Bits) : contents w 0 = w.head? := by
  cases w <;> simp [contents]

theorem contents_push (w : Bits) (b : Bool) :
    ((contents w).shift .left).write (some b) = contents (b::w) := by
  funext i
  rcases lt_trichotomy i 0 with neg|zero|pos
  · simp [Tape.write,Tape.shift,contents,neg,neg.ne,show i-1 < 0 by omega]
  · subst i
    rfl
  · simp only [Tape.write,Tape.shift,contents,ite_eq_right pos.ne',ite_eq_right (by omega : ¬ i - 1 < 0),
      ite_eq_right (by omega : ¬ i < 0)]
    rw [show i.toNat = (i-1).toNat + 1 by omega,List.getElem?_cons_succ]

theorem contents_pop (w : Bits) (b : Bool) :
    (contents (b::w)).act none .right = contents w := by
  funext i
  by_cases neg : i < 0
  · simp only [Tape.act,Tape.shift,Tape.write,contents,ite_eq_left neg]
    split
    · rfl
    · rw [ite_eq_left (by omega : i+1 < 0)]
  · simp only [Tape.act,Tape.shift,Tape.write,contents,ite_eq_right (by omega : i+1 ≠ 0),
      ite_eq_right (by omega : ¬ i+1 < 0),ite_eq_right neg]
    rw [show (i+1).toNat = i.toNat + 1 by omega,List.getElem?_cons_succ]

instance regFintype : Fintype Reg where
  elems := {.port .data,.port .side,.port .env,.buf,.need}
  complete := by
    rintro (i|_|_)
    · cases i <;> simp
    · simp
    · simp

theorem tapes : Fintype.card Reg = 5 := by decide
theorem alphabet : Fintype.card Symbol = 3 := by decide

end Lemmata.PerfectComm.StabGen.Turing
