module

public import Lemmata.PerfectComm.Deterministic.Sharp.Large
public import Lemmata.PerfectComm.Deterministic.Sharp.Small

@[expose] public section

/-! The numerical coefficient holds for all the rows and all the
columns of a literal system, including the affine normalization. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} [Fintype α] {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j k d : ℕ} {a b : ℝ}

variable [Labels α] [Nonempty α]

def generate (G : SimpleGraph α) : Tree α Unit :=
  if 28 ≤ digits (digits (Fintype.card α)) then Level.generate G else Halve.generate G

def formulation (G : SimpleGraph α) := LP.compile (generate G)

theorem checked (pg : Perfect G) :
    Checked G univ (241000 * rowscale (Fintype.card α)) (generate G) (Finish.End G) := by
  unfold generate
  split
  next h => exact Level.checked pg h
  next h => exact Halve.checked G (by omega)

theorem room_of_margin {c : ℕ} (p : 0 < n) (size : m+1 ≤ 2^k) (gap : m+k+3 ≤ c) :
    (m*n+1)*2^(m*n)*2^n*2 ≤ 2^(c*n) := by
  have sm : m*n+1 ≤ 2^(k+n) := by
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul size (Nat.lt_two_pow_self (n:=n)).le)
    rw [add_mul,one_mul]; omega
  apply (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right (2^(m*n)) sm))).trans
  rw [← pow_add,← pow_add,← pow_succ]
  apply Nat.pow_le_pow_right (by decide)
  apply le_trans _ (Nat.mul_le_mul_right n gap)
  rw [add_mul,add_mul]
  have := Nat.le_mul_of_pos_right k p
  omega

theorem room (p : 0 < n) :
    (241000*n+1)*2^(241000*n)*2^n*2 ≤ 2^((2^18)*n) :=
  room_of_margin (k:=18) p (by decide) (by decide)

omit [Labels α] [Nonempty α] in
theorem precise_of_checked {T : Tree α Unit} {c : ℕ} (pg : Perfect G)
    (h : Checked G univ (m*rowscale (Fintype.card α)) T (Finish.End G))
    (size : m+1 ≤ 2^k) (gap : m+k+3 ≤ c) :
    let b := c * rowscale (Fintype.card α)
    let Q := LP.compile T
    Exact G Q b ∧ Q.card + 1 ≤ 2^b ∧ (LP.columns Q).card ≤ 2^b := by
  let n := Fintype.card α
  let B := rowscale n
  let b := c * B
  let Q := LP.compile T
  have log : digits n ≤ B := Nat.le_mul_of_pos_right _ (pow_pos (digits_pos _) 2)
  have order : n+1 ≤ 2^B := (below n).trans_le (Nat.pow_le_pow_right (by decide) log)
  have cap : T.nodes * (n+1)*2 ≤ 2^b :=
    (Nat.mul_le_mul_right 2 (Nat.mul_le_mul h.size.2.2.2 order)).trans
      (room_of_margin ((digits_pos n).trans_le log) size gap)
  have rows : Q.card+1 ≤ 2^b := by
    apply (Nat.add_le_add_left (show 1 ≤ n+1 by omega) Q.card).trans
    apply (LP.size T).trans
    rw [show 2*(Fintype.card α+1)*T.nodes = T.nodes*(n+1)*2 by unfold n; ring]
    exact cap
  have cols : (LP.columns Q).card ≤ 2^b :=
    (LP.columns_size T).trans ((Nat.le_mul_of_pos_right _ (by decide : 0 < 2)).trans cap)
  have more : 2^b ≤ 2^(2*b) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨⟨LP.exact_extension pg h,LP.exact_projection pg h,?_,rows.trans more,cols.trans more⟩,
    rows,cols⟩
  exact (card_filter_le _ _).trans ((Nat.le_succ Q.card).trans rows)

theorem precise (pg : Perfect G) :
    let b := 2^18 * rowscale (Fintype.card α)
    let Q := formulation G
    Exact G Q b ∧ Q.card + 1 ≤ 2^b ∧ (LP.columns Q).card ≤ 2^b :=
  precise_of_checked (k:=18) pg (checked pg) (by decide) (by decide)

end Lemmata.PerfectComm.StabGen.Sharp
