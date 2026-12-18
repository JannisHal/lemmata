module

public import Lemmata.PerfectComm.Deterministic.Stack.Machine

@[expose] public section

/-! Move the next self-delimiting binary tree to the scratch
stack in reverse. The second scratch stack counts pending children.
An internal node increases the count by one, and a leaf decreases
it by one. Every consumed bit costs five elementary transitions. -/

namespace Lemmata.PerfectComm.StabGen.Stack
open StabGen.Binary (Cell BitProg)
open Slot Reg
variable {i j : Slot} {m : Mem} {x y z : State} {a b c : ℕ} {u v w d s e : Bits}
  {p q r : Cmd} {t : Guard}

def scanStep (i : Slot) : Cmd :=
  .branch (.one (.port i))
    (.pop (.port i) >>>ₛ .push .buf true >>>ₛ .push .need true)
    (.pop (.port i) >>>ₛ .push .buf false >>>ₛ .pop .need)

def scanLoop (i : Slot) : Cmd := .loop (.live .need) (scanStep i)
def scan (i : Slot) : Cmd := .push .need true >>>ₛ scanLoop i

theorem scan_bit (m : Mem) (i : Slot) (d u v : Bits) (b : Bool) :
    Runs (scanStep i) ⟨m.set i (b::d),u,true::v⟩
      ⟨m.set i d,b::u,if b then true::true::v else v⟩ 4 := by
  cases b with
  | false =>
    apply Runs.no (a:=3)
    · simp [Guard.test,State.get]
    · have h := @Runs.pop ⟨m.set i (false::d),u,true::v⟩ (port i)
      simpa [State.push,State.pop,State.get,State.set] using h.seq ((Runs.push _ buf false).seq (Runs.pop _ need))
  | true =>
    apply Runs.yes (a:=3)
    · simp [Guard.test,State.get]
    · have h := @Runs.pop ⟨m.set i (true::d),u,true::v⟩ (port i)
      simpa [State.push,State.pop,State.get,State.set] using h.seq ((Runs.push _ buf true).seq (Runs.push _ need true))

theorem scan_part (X : Cell)
    (tail : Runs (scanLoop i) ⟨m.set i d,X.bits.reverse ++ u,v⟩ z a) :
    Runs (scanLoop i) ⟨m.set i (X.bits ++ d),u,true::v⟩ z (5*X.len+a) := by
  induction X generalizing d u v a with
  | nil =>
    exact Runs.more rfl (scan_bit m i d u v false) tail
  | node l r left right =>
    simp only [Cell.bits,List.reverse_cons,List.reverse_append,List.append_assoc,
      List.singleton_append] at tail
    have H := right (u:=l.bits.reverse ++ true::u) (v:=v) (d:=d) tail
    have B := left (u:=true::u) (v:=true::v) (d:=r.bits ++ d) H
    simp only [Cell.bits,List.cons_append,List.append_assoc,Cell.len]
    exact (Runs.more rfl (scan_bit m i _ u v true) B).mono (by omega)

theorem scan_ok (i : Slot) (m : Mem) (X : Cell) (d : Bits) :
    Runs (scan i) (clean (m.set i (X.bits ++ d))) ⟨m.set i d,X.bits.reverse,[]⟩
      (5*X.len+2) := by
  have stop : Runs (scanLoop i) ⟨m.set i d,X.bits.reverse ++ [],[]⟩
      ⟨m.set i d,X.bits.reverse,[]⟩ 1 := by rw [List.append_nil]; exact .done rfl
  exact ((Runs.push _ need true).seq (scan_part X stop)).mono (by omega)

end Lemmata.PerfectComm.StabGen.Stack
