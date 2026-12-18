module

public import Lemmata.PerfectComm.Deterministic.Binary.Sort
public import Lemmata.PerfectComm.Deterministic.Time.Execute

@[expose] public section

/-! No primitive operations on numbers or tables remain. The only
instructions producing an unbounded number of bits from a short
operand are covered by explicit bounds from the output width. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

open StabGen.Time (Tape Bits Fits)
variable {r z : I → ℚ} {A B : I → Tape} {P Q : I → List Tape}

theorem power_fits {n m : ℕ} (h : Fits (Tape.nat (2^n)).read m) : n ≤ m := by
  have b := h.2 (↑(2^n:ℕ)) (by simp)
  have := b.nat_bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this

theorem range_fits {n m : ℕ}
    (h : Fits (Tape.frame ((List.range n).map Tape.nat)).read m) : n ≤ m := by
  rw [Tape.read_frame] at h
  have b := (Time.Word.frame_ge _).trans h.1
  simpa only [List.length_map,List.length_range] using b

theorem Test.tape {H : I → Prop} [∀ i, Decidable (H i)] (h : Test s H) :
    Can s (fun i => Tape.bool (decide (H i))) := by
  apply Can.boolTape
  exact Can.congr h (fun _ => decide_eq_decide.mpr Iff.rfl)

theorem Can.atom (h : Can s A) (o : Time.Op)
    (k : Small s.base a) (out : ∀ i, Fits (Tape.apply o (A i)).read (a i)) :
    Can s (fun i => Tape.apply o (A i)) := by
  cases o with
  | input => exact h
  | blank => exact nil _ _
  | lit n => exact fixed _ _
  | left => exact h.left
  | right => exact h.right
  | eq => exact (h.left.lexEq h.right).tape
  | le => exact (h.left.lex h.right).tape
  | add => exact (h.left.head.qadd h.right.head).single
  | neg => exact h.head.qneg.single
  | mul => exact (h.left.head.qmul h.right.head).single
  | inv => exact h.head.qinv.single
  | floor => exact h.head.qfloor.natTape
  | half => exact (h.head.qfloor.div (fixed _ 2)).natTape
  | digits => exact h.head.qfloor.ndigits.natTape
  | pow2 => exact (h.head.qfloor.pow2 (k.mono (fun i => power_fits (out i)))).natTape
  | len => exact h.parse.nlength.natTape
  | index => exact h.left.parse.getD h.right.head.qfloor (nil _ _)
  | append => exact h.left.append h.right
  | flatten => exact h.parse.flatten
  | sorted => exact h.parse.sort.frame
  | range =>
    have n := h.head.qfloor.range (k.mono (fun i => range_fits (out i)))
    exact (n.map (fun _ => Tape.nat) (by intro J t f r y v _; exact v.natTape)).frame
  | sum =>
    have l := h.parse.map (fun _ => Tape.head) (by intro J t f r y v _; exact v.head)
    exact l.qsum.single
  | wrap => exact (fixed _ 0).cons h
  | tail => exact h.tail

end Lemmata.PerfectComm.StabGen.Binary
