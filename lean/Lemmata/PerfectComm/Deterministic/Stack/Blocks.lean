module

public import Lemmata.PerfectComm.Deterministic.Stack.Transfer

@[expose] public section

/-! Operations on the three working stacks. Data holds the operand,
side holds saved expressions and loop frames, and env holds the
environment of each nested fold. -/

namespace Lemmata.PerfectComm.StabGen.Stack
open StabGen.Binary (Cell BitProg)
open Slot Reg
variable {i j : Slot} {m : Mem} {x y z : State} {a b c : ℕ} {u v w d s e : Bits}
  {p q r : Cmd} {t : Guard}

variable (X : Cell) (d s e : Bits)

theorem dropData :
    Runs (discard data) (st (X.bits++d) s e) (st d s e) (10*X.len+3) :=
  discard_ok data ⟨d,s,e⟩ X d

theorem dropEnv :
    Runs (discard env) (st d s (X.bits++e)) (st d s e) (10*X.len+3) :=
  discard_ok env ⟨d,s,e⟩ X e

theorem takeData :
    Runs (move data side) (st (X.bits++d) s e) (st d (X.bits++s) e) (10*X.len+3) :=
  move_ok (i:=data) (j:=side) (by decide) ⟨d,s,e⟩ X d

theorem takeSide :
    Runs (move side data) (st d (X.bits++s) e) (st (X.bits++d) s e) (10*X.len+3) :=
  move_ok (i:=side) (j:=data) (by decide) ⟨d,s,e⟩ X s

theorem saveEnv :
    Runs (move data env) (st (X.bits++d) s e) (st d s (X.bits++e)) (10*X.len+3) :=
  move_ok (i:=data) (j:=env) (by decide) ⟨d,s,e⟩ X d

theorem duplicate :
    Runs (copy data side) (st (X.bits++d) s e) (st (X.bits++d) (X.bits++s) e) (10*X.len+3) :=
  copy_ok (i:=data) (j:=side) (by decide) ⟨d,s,e⟩ X d

theorem recallEnv :
    Runs (copy env data) (st d s (X.bits++e)) (st (X.bits++d) s (X.bits++e)) (10*X.len+3) :=
  copy_ok (i:=env) (j:=data) (by decide) ⟨d,s,e⟩ X e

theorem tag (x : Bool) : Runs (.push (port data) x) (st d s e) (st (x::d) s e) 1 :=
  .push _ _ _

theorem untag (x : Bool) : Runs (.pop (port data)) (st (x::d) s e) (st d s e) 1 :=
  .pop _ _

theorem mark (x : Bool) : Runs (.push (port side) x) (st d s e) (st d (x::s) e) 1 :=
  .push _ _ _

theorem unmark (x : Bool) : Runs (.pop (port side)) (st d (x::s) e) (st d s e) 1 :=
  .pop _ _

def putBits : Bits → Cmd
  | [] => .skip
  | b::w => putBits w >>>ₛ .push (port data) b

theorem put_ok (w : Bits) : Runs (putBits w) (st d s e) (st (w++d) s e) (w.length+1) := by
  induction w with
  | nil => exact .skip _
  | cons b w ih => exact ih.seq (tag _ _ _ b)

def leftCode : Cmd :=
  .branch (.one (port data))
    (.pop (port data) >>>ₛ move data side >>>ₛ discard data >>>ₛ move side data) .skip

def rightCode : Cmd :=
  .branch (.one (port data)) (.pop (port data) >>>ₛ discard data) .skip

@[simp] theorem node_bits (X Y : Cell) (d : Bits) :
    (Cell.node X Y).bits ++ d = true :: (X.bits ++ (Y.bits ++ d)) := by
  simp [Cell.bits]

theorem left_ok : Runs leftCode (st (X.bits++d) s e) (st (X.left.bits++d) s e)
    (20*X.len+12) := by
  cases X with
  | nil => exact (Runs.no rfl (.skip _)).mono (by decide)
  | node h t =>
    rw [node_bits,Cell.left,Cell.len]
    have H := (untag _ s e true).seq ((takeData h (t.bits++d) s e).seq
      ((dropData t d _ e).seq (takeSide h d s e)))
    exact (Runs.yes rfl H).mono (by omega)

theorem right_ok : Runs rightCode (st (X.bits++d) s e) (st (X.right.bits++d) s e)
    (10*X.len+6) := by
  cases X with
  | nil => exact (Runs.no rfl (.skip _)).mono (by decide)
  | node h t =>
    rw [node_bits,Cell.right,Cell.len]
    exact (Runs.yes rfl ((untag _ s e true).seq (dropData h (t.bits++d) s e))).mono (by omega)

end Lemmata.PerfectComm.StabGen.Stack
