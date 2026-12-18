module

public import Lemmata.PerfectComm.Deterministic.Stack.Frames

@[expose] public section

/-! Running the body once per stored element. Each call restores
the enclosing frame. The first marker of value zero ends the loop. -/

namespace Lemmata.PerfectComm.StabGen.Stack
open StabGen.Binary (Cell BitProg)
open Slot Reg
variable {i j : Slot} {m : Mem} {x y z : State} {a b c : ℕ} {u v w d s e : Bits}
  {p q r : Cmd} {t : Guard}

open StabGen.Binary (sweep)
variable {P : BitProg} {k : ℕ} {E V L X H : Cell}

def Implements (P : BitProg) (p : Cmd) (k : ℕ) :=
  ∀ (X : Cell) (d s e : Bits), Runs p (st (X.bits++d) s e)
    (st ((P.execute X).1.bits++d) s e) (k*(P.execute X).2)

def restore : Cmd :=
  .pop (port side) >>>ₛ move side data >>>ₛ .push (port data) true >>>ₛ
    copy env data >>>ₛ .push (port data) true

def consume (p : Cmd) := Cmd.loop (.one (port side)) (restore >>>ₛ p)

def foldCode (p : Cmd) :=
  prepare >>>ₛ consume p >>>ₛ .pop (port side) >>>ₛ discard env

theorem restore_ok (H E V : Cell) (d s e : Bits) :
    Runs restore (st (V.bits++d) (true::(H.bits++s)) (E.bits++e))
      (st ((Cell.node E (.node H V)).bits++d) s (E.bits++e))
      (10*H.len+10*E.len+9) := by
  rw [node_bits,node_bits]
  have B := (unmark _ _ (E.bits++e) true).seq ((takeSide H (V.bits++d) s _).seq
    ((tag _ _ _ true).seq ((recallEnv E _ s e).seq (tag _ _ _ true))))
  exact B.mono (by omega)

theorem unwind_step (h : Implements P p k) (H : Cell)
    (fin : Runs (consume p) (st ((P.execute (.node E (.node H V))).1.bits++d) s (E.bits++e))
      z a) :
    Runs (consume p) (st (V.bits++d) (true::(H.bits++s)) (E.bits++e))
      z ((k+12)*((P.execute (.node E (.node H V))).2+1)+a) := by
  have work := (restore_ok H E V d s e).seq (h _ _ _ _)
  have pay := P.charged (.node E (.node H V))
  rw [Cell.len,Cell.len] at pay
  exact (Runs.more rfl work fin).mono (by rw [Nat.add_mul,Nat.mul_add]; omega)

theorem unwind (h : Implements P p k) (L : Cell)
    (fin : Runs (consume p) (st ((sweep P.execute E V L).1.bits++d) s (E.bits++e)) z a) :
    Runs (consume p) (st (V.bits++d) (saved L s) (E.bits++e))
      z ((k+12)*(sweep P.execute E V L).2+a) := by
  induction L generalizing s a with
  | nil => exact fin.mono (Nat.le_add_left ..)
  | node h₁ t _ ih =>
    rw [Binary.sweep_node] at fin ⊢
    rw [saved]
    have B := ih (unwind_step (H:=h₁) (V:=(sweep P.execute E V t).1) h fin)
    exact B.mono (by ring_nf; exact le_rfl)

theorem fold_ok (h : Implements P p k) : Implements (.fold P) (foldCode p) (k+100) := by
  intro X d s e
  let E := X.left
  let V := X.right.right
  let L := X.right.left
  let T := sweep P.execute E V L
  have stop : Runs (consume p) (st (T.1.bits++d) (false::s) (E.bits++e))
      (st (T.1.bits++d) (false::s) (E.bits++e)) 1 := .done rfl
  have B := (prepare_ok X d s e).seq ((unwind (E:=E) (V:=V) h L stop).seq
    ((unmark _ s _ false).seq (dropEnv E _ s e)))
  apply B.mono
  change _ ≤ (k+100)*(T.2+X.len+T.1.len+1)
  have le : E.len ≤ X.len := left_small _
  change (30*X.len+12)+((k+12)*T.2+1+(1+(10*E.len+3))) ≤ _
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_add k,Nat.mul_add k,Nat.mul_add k]
  omega

end Lemmata.PerfectComm.StabGen.Stack
