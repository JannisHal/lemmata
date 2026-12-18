module

public import Lemmata.PerfectComm.Deterministic.Stack.Blocks

@[expose] public section

/-! Enter a fold and save the list elements in reverse order.
A zero tag on the side stack delimits this fold from its callers. -/

namespace Lemmata.PerfectComm.StabGen.Stack
open StabGen.Binary (Cell BitProg)
open Slot Reg
variable {i j : Slot} {m : Mem} {x y z : State} {a b c : ℕ} {u v w d s e : Bits}
  {p q r : Cmd} {t : Guard}

def start : Cmd :=
  .branch (.one (port data))
    (.pop (port data) >>>ₛ move data env >>>ₛ
      .branch (.one (port data)) (.pop (port data)) (.push (port data) false))
    (.push (port env) false >>>ₛ .push (port data) false)

def packStep : Cmd :=
  .pop (port data) >>>ₛ move data side >>>ₛ .push (port side) true

def loadStack := Cmd.loop (.one (port data)) packStep

def saved : Cell → Bits → Bits
  | .nil,s => s
  | .node h t,s => saved t (true :: (h.bits ++ s))

variable (X L Z : Cell) (d s e : Bits)

theorem start_ok :
    Runs start (st (X.bits++d) s e)
      (st (X.right.left.bits ++ (X.right.right.bits ++ d)) s (X.left.bits++e))
      (10*X.len+10) := by
  cases X with
  | nil =>
    exact (Runs.no rfl ((Runs.push _ (port env) false).seq
      (Runs.push _ (port data) false))).mono (by decide)
  | node h t =>
    rw [node_bits,Cell.left,Cell.right,Cell.len]
    cases t with
    | nil =>
      have u := (untag _ s e true).seq ((saveEnv h (Cell.nil.bits++d) s e).seq
        (q:=Cmd.branch (.one (port data)) (.pop (port data)) (.push (port data) false))
        (Runs.no rfl (tag _ _ _ false)))
      exact (Runs.yes rfl u).mono (by omega)
    | node l v =>
      rw [node_bits,Cell.left,Cell.right]
      have u := (untag _ s e true).seq ((saveEnv h (true::(l.bits++(v.bits++d))) s e).seq
        (q:=Cmd.branch (.one (port data)) (.pop (port data)) (.push (port data) false))
        (Runs.yes rfl (untag _ _ _ true)))
      exact (Runs.yes rfl u).mono (by omega)

theorem load_ok : Runs loadStack (st (L.bits++d) s e) (st (false::d) (saved L s) e)
    (16*L.len) := by
  induction L generalizing s with
  | nil => exact (Runs.done rfl).mono (by decide)
  | node h t _ ih =>
    rw [node_bits,saved,Cell.len]
    have u := (untag _ s e true).seq ((takeData h (t.bits++d) s e).seq (mark _ _ _ true))
    exact (Runs.more rfl u (ih _)).mono (by omega)

def prepare : Cmd :=
  start >>>ₛ .push (port side) false >>>ₛ loadStack >>>ₛ .pop (port data)

theorem left_small (x : Cell) : x.left.len ≤ x.len := by
  cases x <;> simp [Cell.left,Cell.len]
  omega

theorem right_small (x : Cell) : x.right.len ≤ x.len := by
  cases x <;> simp [Cell.right,Cell.len]
  omega

theorem prepare_ok : Runs prepare (st (X.bits++d) s e)
    (st (X.right.right.bits++d) (saved X.right.left (false::s)) (X.left.bits++e))
    (30*X.len+12) := by
  have B := (start_ok X d s e).seq ((mark _ _ _ false).seq
    ((load_ok X.right.left (X.right.right.bits++d) _ _).seq (untag _ _ _ false)))
  have := (left_small X.right).trans (right_small X)
  exact B.mono (by omega)

end Lemmata.PerfectComm.StabGen.Stack
