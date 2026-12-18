module

public import Lemmata.PerfectComm.Deterministic.Binary.Core

@[expose] public section

/-! A fixed number of stacks, each holding only bits. A primitive
transition pushes or pops a single bit, tests the top symbol (with
a blank at the bottom), or does nothing. Structured commands are
flattened into finite control in Stack.Control. -/

namespace Lemmata.PerfectComm.StabGen.Stack
open StabGen.Binary (Cell BitProg)

abbrev Bits := List Bool

inductive Slot where
  | data
  | side
  | env
deriving DecidableEq, Repr

structure Mem where
  data : Bits
  side : Bits
  env : Bits
deriving DecidableEq, Repr

def Mem.get (m : Mem) : Slot → Bits
  | .data => m.data
  | .side => m.side
  | .env => m.env

def Mem.set (m : Mem) (i : Slot) (v : Bits) : Mem :=
  match i with
  | .data => {m with data := v}
  | .side => {m with side := v}
  | .env => {m with env := v}

@[simp] theorem Mem.get_set (m : Mem) (i : Slot) (u : Bits) :
    (m.set i u).get i = u := by cases i <;> rfl

@[simp] theorem Mem.set_get (m : Mem) (i : Slot) : m.set i (m.get i) = m := by cases i <;> rfl

@[simp] theorem Mem.set_set (m : Mem) (i : Slot) (u v : Bits) :
    (m.set i u).set i v = m.set i v := by cases i <;> rfl

theorem Mem.get_other {i j : Slot} (ne : i ≠ j) (m : Mem) (u : Bits) :
    (m.set i u).get j = m.get j := by cases i <;> cases j <;> simp_all [get,set]

theorem Mem.switch {i j : Slot} (ne : i ≠ j) (m : Mem) (u v : Bits) :
    (m.set i u).set j v = (m.set j v).set i u := by cases i <;> cases j <;> simp_all [set]

inductive Reg where
  | port (i : Slot)
  | buf
  | need
deriving DecidableEq, Repr

structure State where
  mem : Mem
  buf : Bits
  need : Bits
deriving DecidableEq, Repr

def State.get (x : State) : Reg → Bits
  | .port i => x.mem.get i
  | .buf => x.buf
  | .need => x.need

def State.set (x : State) (i : Reg) (v : Bits) : State :=
  match i with
  | .port j => {x with mem := x.mem.set j v}
  | .buf => {x with buf := v}
  | .need => {x with need := v}

def State.push (x : State) (i : Reg) (b : Bool) : State := x.set i (b :: x.get i)
def State.pop (x : State) (i : Reg) : State := x.set i (x.get i).tail

def clean (m : Mem) : State := ⟨m,[],[]⟩
def st (u v w : Bits) := clean ⟨u,v,w⟩

inductive Guard where
  | live (i : Reg)
  | one (i : Reg)
deriving Repr

def Guard.test (t : Guard) (x : State) : Bool :=
  match t with
  | .live i => !(x.get i).isEmpty
  | .one i => (x.get i).headD false

inductive Cmd where
  | skip
  | push (r : Reg) (b : Bool)
  | pop (r : Reg)
  | seq (p q : Cmd)
  | branch (t : Guard) (p q : Cmd)
  | loop (t : Guard) (p : Cmd)
deriving Repr

infixr:68 " >>>ₛ " => Cmd.seq

inductive Runs : Cmd → State → State → ℕ → Prop where
  | skip (x : State) : Runs .skip x x 1
  | push (x : State) (i : Reg) (b : Bool) : Runs (.push i b) x (x.push i b) 1
  | pop (x : State) (i : Reg) : Runs (.pop i) x (x.pop i) 1
  | seq {x y z : State} {p q : Cmd} {a b : ℕ} :
      Runs p x y a → Runs q y z b → Runs (p >>>ₛ q) x z (a+b)
  | yes {x y : State} {p q : Cmd} {t : Guard} {a : ℕ} :
      t.test x = true → Runs p x y a → Runs (.branch t p q) x y (1+a)
  | no {x y : State} {p q : Cmd} {t : Guard} {a : ℕ} :
      t.test x = false → Runs q x y a → Runs (.branch t p q) x y (1+a)
  | done {x : State} {p : Cmd} {t : Guard} :
      t.test x = false → Runs (.loop t p) x x 1
  | more {x y z : State} {p : Cmd} {t : Guard} {a b : ℕ} :
      t.test x = true → Runs p x y a → Runs (.loop t p) y z b → Runs (.loop t p) x z (1+a+b)
  | mono {x y : State} {p : Cmd} {a b : ℕ} :
      Runs p x y a → a ≤ b → Runs p x y b

end Lemmata.PerfectComm.StabGen.Stack
