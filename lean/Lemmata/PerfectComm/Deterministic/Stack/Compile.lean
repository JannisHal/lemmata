module

public import Lemmata.PerfectComm.Deterministic.Stack.Unwind

@[expose] public section

/-! A compiler from the binary tree language to five stacks, with
a constant simulation factor depending only on the source program. -/

namespace Lemmata.PerfectComm.StabGen.Stack
open StabGen.Binary (Cell BitProg)
open Slot Reg
variable {i j : Slot} {m : Mem} {x y z : State} {a b c : ℕ} {u v w d s e : Bits}
  {p q r : Cmd} {t : Guard}

variable {P Q R : BitProg} {k l m : ℕ}

def makePair (p q : Cmd) : Cmd :=
  copy data side >>>ₛ q >>>ₛ move side data >>>ₛ p >>>ₛ .push (port data) true

def restoreInput : Cmd := discard data >>>ₛ move side data

def choose (p q r : Cmd) : Cmd :=
  copy data side >>>ₛ p >>>ₛ .branch (.one (port data))
    (restoreInput >>>ₛ q) (restoreInput >>>ₛ r)

def compile : BitProg → Cmd
  | .lit X => discard data >>>ₛ putBits X.bits
  | .input => .skip
  | .left => leftCode
  | .right => rightCode
  | .seq P Q => compile P >>>ₛ compile Q
  | .pair P Q => makePair (compile P) (compile Q)
  | .cond P Q R => choose (compile P) (compile Q) (compile R)
  | .fold P => foldCode (compile P)

def factor : BitProg → ℕ
  | .lit _ | .input | .left | .right => 100
  | .seq P Q | .pair P Q => factor P + factor Q + 100
  | .cond P Q R => factor P + factor Q + factor R + 100
  | .fold P => factor P + 100

theorem seq_ok (h : Implements P p k) (g : Implements Q q l) :
    Implements (.seq P Q) (p >>>ₛ q) (k+l+100) := by
  intro X d s e
  apply ((h X d s e).seq (g _ _ _ _)).mono
  simp only [BitProg.execute,Binary.pay,Nat.add_mul,Nat.mul_add]
  omega

theorem pair_ok (h : Implements P p k) (g : Implements Q q l) :
    Implements (.pair P Q) (makePair p q) (k+l+100) := by
  intro X d s e
  have work := (duplicate X d s e).seq ((g _ _ _ _).seq ((takeSide X _ s e).seq
    ((h X _ _ _).seq (tag _ _ _ true))))
  simp only [BitProg.execute,Binary.pay,node_bits,makePair]
  apply work.mono
  simp only [Nat.add_mul,Nat.mul_add]
  omega

theorem guard_flag (X : Cell) (d s e : Bits) :
    (Guard.one (port data)).test (st (X.bits++d) s e) = X.flag := by
  cases X <;> rfl

theorem cond_ok (h : Implements P p k) (g : Implements Q q l) (v : Implements R r m) :
    Implements (.cond P Q R) (choose p q r) (k+l+m+100) := by
  intro X d s e
  let T := P.execute X
  have reset : Runs restoreInput (st (T.1.bits++d) (X.bits++s) e)
      (st (X.bits++d) s e) (10*T.1.len+3+(10*X.len+3)) :=
    (dropData _ _ _ _).seq (takeSide _ _ _ _)
  have pay : X.len + T.1.len + 1 ≤ T.2 := P.charged X
  have flag := guard_flag T.1 d (X.bits++s) e
  cases eq : T.1.flag with
  | true =>
    have u := (reset.seq (g X d s e))
    have go := Runs.yes (q:=restoreInput >>>ₛ r) (flag.trans eq) u
    unfold T at eq pay go
    simp only [BitProg.execute,Binary.pay,eq,↓reduceIte]
    apply ((duplicate X d s e).seq ((h X _ _ _).seq go)).mono
    simp only [Nat.add_mul,Nat.mul_add]
    omega
  | false =>
    have u := reset.seq (v X d s e)
    have go := Runs.no (p:=restoreInput >>>ₛ q) (flag.trans eq) u
    unfold T at eq pay go
    simp only [BitProg.execute,Binary.pay,eq,Bool.false_eq_true,↓reduceIte]
    apply ((duplicate X d s e).seq ((h X _ _ _).seq go)).mono
    simp only [Nat.add_mul,Nat.mul_add]
    omega

theorem implements (P : BitProg) : Implements P (compile P) (factor P) := by
  induction P with
  | lit Y =>
    intro X d s e
    apply ((dropData X d s e).seq (put_ok _ _ _ Y.bits)).mono
    simp only [Cell.length_bits,BitProg.execute,Binary.pay,factor]
    omega
  | input =>
    intro X d s e
    exact (Runs.skip _).mono (by simp only [BitProg.execute,Binary.pay,factor]; omega)
  | left =>
    intro X d s e
    exact (left_ok X d s e).mono (by simp only [BitProg.execute,Binary.pay,factor]; omega)
  | right =>
    intro X d s e
    exact (right_ok X d s e).mono (by simp only [BitProg.execute,Binary.pay,factor]; omega)
  | seq P Q h g => exact seq_ok h g
  | pair P Q h g => exact pair_ok h g
  | cond P Q R h g v => exact cond_ok h g v
  | fold P h => exact fold_ok h

end Lemmata.PerfectComm.StabGen.Stack
