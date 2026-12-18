module

public import Lemmata.PerfectComm.Deterministic.Stack.Tape

@[expose] public section

/-! A deterministic five-tape Turing machine. A transition depends only
on the finite control state and the five scanned symbols. It simultaneously
writes one symbol per tape and moves each head by at most one cell.
The absent control state halts. -/

namespace Lemmata.PerfectComm.StabGen.Turing
open StabGen.Stack (Bits Reg State Guard Instr)

abbrev Tapes := Reg → Tape
abbrev Heads := Reg → Symbol
abbrev Configuration (Q : Type) := Option Q × Tapes

structure Action (Q : Type) where
  dest : Option Q
  write : Heads
  move : Reg → Move

structure Machine (Q : Type) where
  start : Q
  step : Q → Heads → Action Q

variable {Q : Type}

def scan (v : Tapes) : Heads := fun i => v i 0

def Action.apply (a : Action Q) (v : Tapes) : Configuration Q :=
  (a.dest,fun i => (v i).act (a.write i) (a.move i))

def Machine.next (M : Machine Q) : Configuration Q → Configuration Q
  | (none,v) => (none,v)
  | (some k,v) => (M.step k (scan v)).apply v

/-- All tapes other than the first are blank. Bit zero of the word is
under the first head. The same convention is used at termination. -/
def load (u : Bits) : Tapes := fun i => if i = .port .data then contents u else fun _ => none

def Machine.run (M : Machine Q) (u : Bits) (k : ℕ) : Configuration Q :=
  M.next^[k] (some M.start,load u)

def store (x : State) : Tapes := fun i => contents (x.get i)

theorem load_eq (u : Bits) : load u = store (Stack.st u [] []) := by
  have empty : contents [] = fun _ => none := by funext i; simp [contents]
  funext i
  cases i with
  | port s => cases s <;> first | rfl | exact empty.symm
  | buf | need => exact empty.symm

def test (t : Guard) (v : Heads) : Bool :=
  match t with
  | .live i => (v i).isSome
  | .one i => (v i).getD false

theorem test_store (t : Guard) (x : State) : test t (scan (store x)) = t.test x := by
  cases t with
  | live i | one i => simp only [test,scan,store,contents_head,Guard.test]; cases x.get i <;> rfl

/-- A push first moves left. Every other operation waits one tick. -/
def prepare (k : Q) (op : Instr (Option Q)) (h : Heads) : Action (Q ⊕ Q) :=
  ⟨some (.inr k),h,fun j =>
    match op with
    | .push i _ _ => if j = i then .left else .stay
    | _ => .stay⟩

/-- Complete the instruction on the second tick. A pop clears the
cell before moving right. Popping an empty stack does nothing. -/
def perform (op : Instr (Option Q)) (h : Heads) : Action (Q ⊕ Q) :=
  match op with
  | .skip d => ⟨d.map Sum.inl,h,fun _ => .stay⟩
  | .test t a b => ⟨(if test t h then a else b).map Sum.inl,h,fun _ => .stay⟩
  | .push i b d =>
    ⟨d.map Sum.inl,fun j => if j = i then some b else h j,fun _ => .stay⟩
  | .pop i d =>
    ⟨d.map Sum.inl,fun j => if j = i then none else h j,
      fun j => if j = i ∧ (h j).isSome then .right else .stay⟩

def simulate (M : Stack.Machine Q) : Machine (Q ⊕ Q) :=
  ⟨.inl M.start,fun phase =>
    match phase with
    | .inl k => prepare k (M.code k)
    | .inr k => perform (M.code k)⟩

end Lemmata.PerfectComm.StabGen.Turing
