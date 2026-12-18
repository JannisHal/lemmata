module

public import Lemmata.PerfectComm.Deterministic.Stack.Machine

@[expose] public section

/-! Flatten structured commands to a finite transition table. Every
entry performs exactly one elementary operation. An absent successor
is the halting state, and a loop returns to its own test. -/

namespace Lemmata.PerfectComm.StabGen.Stack

inductive Instr (R : Type) where
  | skip (next : R)
  | push (r : Reg) (b : Bool) (next : R)
  | pop (r : Reg) (next : R)
  | test (t : Guard) (yes no : R)

variable {Q : Type}
abbrev Code (Q : Type) := Q → Instr (Option Q)

structure Machine (Q : Type) where
  code : Code Q
  start : Q

def Key : Cmd → Type
  | .skip | .push .. | .pop .. => Unit
  | .seq p q => Key p ⊕ Key q
  | .branch _ p q => Option (Key p ⊕ Key q)
  | .loop _ p => Option (Key p)

instance keyFintype : (p : Cmd) → Fintype (Key p)
  | .skip | .push .. | .pop .. => inferInstanceAs (Fintype Unit)
  | .seq p q =>
    let _ := keyFintype p
    let _ := keyFintype q
    inferInstanceAs (Fintype (Key p ⊕ Key q))
  | .branch _ p q =>
    let _ := keyFintype p
    let _ := keyFintype q
    inferInstanceAs (Fintype (Option (Key p ⊕ Key q)))
  | .loop _ p =>
    let _ := keyFintype p
    inferInstanceAs (Fintype (Option (Key p)))

def first : (p : Cmd) → Key p
  | .skip | .push .. | .pop .. => ()
  | .seq p _ => Sum.inl (first p)
  | .branch .. | .loop .. => none

/-- Labels for the whole block are assigned by the enclosing block.
After the final instruction, transfer control to the supplied exit. -/
def table : (c : Cmd) → (Key c → Q) → Option Q → Key c → Instr (Option Q)
  | .skip, _, d => fun _ => .skip d
  | .push i b, _, d => fun _ => .push i b d
  | .pop i, _, d => fun _ => .pop i d
  | .seq p q, f, d =>
    Sum.elim (table p (fun k => f (.inl k)) (some (f (.inr (first q)))))
      (table q (fun k => f (.inr k)) d)
  | .branch t p q, f, d => fun
    | none => .test t (some (f (some (.inl (first p))))) (some (f (some (.inr (first q)))))
    | some (.inl k) => table p (fun j => f (some (.inl j))) d k
    | some (.inr k) => table q (fun j => f (some (.inr j))) d k
  | .loop t p, f, d => fun
    | none => .test t (some (f (some (first p)))) d
    | some k => table p (fun j => f (some j)) (some (f none)) k

def lower (p : Cmd) : Machine (Key p) := ⟨table p id none, first p⟩

def Block (code : Code Q) : Cmd → Option Q → Option Q → Prop
  | .skip, a, d => ∃ k, a = some k ∧ code k = .skip d
  | .push i b, a, d => ∃ k, a = some k ∧ code k = .push i b d
  | .pop i, a, d => ∃ k, a = some k ∧ code k = .pop i d
  | .seq p q, a, d => ∃ b, Block code p a b ∧ Block code q b d
  | .branch t p q, a, d =>
    ∃ k b c, a = some k ∧ code k = .test t b c ∧ Block code p b d ∧ Block code q c d
  | .loop t p, a, d =>
    ∃ k b, a = some k ∧ code k = .test t b d ∧ Block code p b a

theorem table_ok (c : Cmd) (code : Code Q) (f : Key c → Q) (d : Option Q)
    (h : ∀ i, code (f i) = table c f d i) :
    Block code c (some (f (first c))) d := by
  induction c generalizing d with
  | skip | push | pop => exact ⟨_,rfl,h ()⟩
  | seq p q hp hq =>
    exact ⟨_,hp (fun k => f (.inl k)) (some (f (.inr (first q)))) (fun k => h (.inl k)),
      hq (fun k => f (.inr k)) d (fun k => h (.inr k))⟩
  | branch t p q hp hq =>
    exact ⟨_,_,_,rfl,h none,
      hp (fun k => f (some (.inl k))) d (fun k => h (some (.inl k))),
      hq (fun k => f (some (.inr k))) d (fun k => h (some (.inr k)))⟩
  | loop t p hp =>
    exact ⟨_,_,rfl,h none,hp (fun k => f (some k)) (some (f none)) (fun k => h (some k))⟩

theorem lower_ok (p : Cmd) : Block (lower p).code p (some (lower p).start) none :=
  table_ok p (lower p).code id none (fun _ => rfl)

end Lemmata.PerfectComm.StabGen.Stack
