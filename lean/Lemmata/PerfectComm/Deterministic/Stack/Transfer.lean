module

public import Lemmata.PerfectComm.Deterministic.Stack.Scan

@[expose] public section

/-! Discard, move and copy self-delimiting values. The saved stack
suffixes are arbitrary, so these operations compose inside loops. -/

namespace Lemmata.PerfectComm.StabGen.Stack
open StabGen.Binary (Cell BitProg)
open Slot Reg
variable {i j : Slot} {m : Mem} {x y z : State} {a b c : ℕ} {u v w d s e : Bits}
  {p q r : Cmd} {t : Guard}

inductive Target where
  | none
  | one (i : Slot)
  | two (i j : Slot)

def Target.deliver (t : Target) (b : Bool) : Cmd :=
  match t with
  | .none => .skip
  | .one i => .push (.port i) b
  | .two i j => .push (.port i) b >>>ₛ .push (.port j) b

def Target.place (t : Target) (m : Mem) (w : Bits) : Mem :=
  match t with
  | .none => m
  | .one i => m.set i (w ++ m.get i)
  | .two i j => (m.set i (w ++ m.get i)).set j (w ++ m.get j)

def Target.OK : Target → Prop
  | .two i j => i ≠ j
  | _ => True

def drainStep (t : Target) :=
  Cmd.branch (.one .buf) (t.deliver true) (t.deliver false) >>>ₛ Cmd.pop .buf

def drain (t : Target) := Cmd.loop (.live .buf) (drainStep t)

def transfer (i : Slot) (t : Target) := scan i >>>ₛ drain t

variable {dst : Target}

theorem place_empty (dst : Target) (m : Mem) : dst.place m [] = m := by
  cases dst <;> simp [Target.place]

theorem place_cons (ok : dst.OK) (m : Mem) (b : Bool) (w : Bits) :
    dst.place (dst.place m [b]) w = dst.place m (w ++ [b]) := by
  cases dst with
  | none => rfl
  | one i => simp [Target.place]
  | two i j =>
    change i ≠ j at ok
    simp only [Target.place,Mem.get_other ok.symm,Mem.get_set]
    rw [Mem.switch ok.symm (m.set i _)]
    simp

theorem deliver_one (ok : dst.OK) (m : Mem) (b : Bool) (w : Bits) :
    Runs (dst.deliver b) ⟨m,w,[]⟩ ⟨dst.place m [b],w,[]⟩ 2 := by
  cases dst with
  | none => exact (Runs.skip _).mono (by decide)
  | one i => exact (Runs.push _ (port i) b).mono (by decide)
  | two i j =>
    change i ≠ j at ok
    have H := (Runs.push ⟨m,w,[]⟩ (port i) b).seq (Runs.push _ (port j) b)
    simpa [State.push,State.get,State.set,Target.deliver,Target.place,Mem.get_other ok] using H

theorem drain_ok (ok : dst.OK) (m : Mem) (w : Bits) :
    Runs (drain dst) ⟨m,w,[]⟩ (clean (dst.place m w.reverse)) (5*w.length+1) := by
  induction w generalizing m with
  | nil =>
    rw [List.reverse_nil,place_empty]
    exact .done rfl
  | cons b w ih =>
    have step : Runs (drainStep dst) ⟨m,b::w,[]⟩ ⟨dst.place m [b],w,[]⟩ 4 := by
      cases b
      · exact (Runs.no rfl (deliver_one ok m false (false::w))).seq (Runs.pop _ buf)
      · exact (Runs.yes rfl (deliver_one ok m true (true::w))).seq (Runs.pop _ buf)
    have H := ih (dst.place m [b])
    rw [place_cons ok] at H
    rw [List.reverse_cons,List.length_cons]
    exact (Runs.more rfl step H).mono (by omega)

theorem transfer_ok (i : Slot) (ok : dst.OK) (m : Mem) (X : Cell) (d : Bits) :
    Runs (transfer i dst) (clean (m.set i (X.bits ++ d)))
      (clean (dst.place (m.set i d) X.bits)) (10*X.len+3) := by
  have B := drain_ok ok (m.set i d) X.bits.reverse
  rw [List.reverse_reverse,List.length_reverse,Cell.length_bits] at B
  exact ((scan_ok i m X d).seq B).mono (by omega)

def discard (i : Slot) := transfer i .none
def move (i j : Slot) := transfer i (.one j)
def copy (i j : Slot) := transfer i (.two i j)

theorem discard_ok (i : Slot) (m : Mem) (X : Cell) (d : Bits) :
    Runs (discard i) (clean (m.set i (X.bits ++ d))) (clean (m.set i d)) (10*X.len+3) :=
  transfer_ok (dst:=.none) i trivial m X d

theorem move_ok (ne : i ≠ j) (m : Mem) (X : Cell) (d : Bits) :
    Runs (move i j) (clean (m.set i (X.bits ++ d)))
      (clean ((m.set i d).set j (X.bits ++ m.get j))) (10*X.len+3) := by
  simpa only [move,Target.place,Mem.get_other ne] using transfer_ok (dst:=.one j) i trivial m X d

theorem copy_ok (ne : i ≠ j) (m : Mem) (X : Cell) (d : Bits) :
    Runs (copy i j) (clean (m.set i (X.bits ++ d)))
      (clean ((m.set i (X.bits ++ d)).set j (X.bits ++ m.get j))) (10*X.len+3) := by
  simpa only [copy,Target.place,Mem.get_other ne,Mem.set_set,Mem.get_set] using
    transfer_ok (dst:=.two i j) i ne m X d

end Lemmata.PerfectComm.StabGen.Stack
