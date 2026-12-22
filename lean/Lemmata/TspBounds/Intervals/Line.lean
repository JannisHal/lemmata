module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Exponential

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-!
A two-state count for a path of switches. An intact link and an unflagged
row have integer weight 41. A broken link and a flagged row have weight 6.
The cubic potential controls the third moment taken over the row flags.
-/

namespace Intervals
open Finset

abbrev Pair := Bool × Bool
abbrev Bits (l : ℕ) := Fin l → Bool
abbrev Pairs (l : ℕ) := Fin l → Pair

def hits (x : Pair) : ℕ := x.1.toNat + x.2.toNat
def wt (a : Bool) : ℕ := if a then 6 else 41
def rowWt (p : Pair) := wt p.1 * wt p.2
def load (s : Bool) (x : Pair) (b : Bool) := s.toNat + 2*b.toNat + hits x

/-- The state is carried from left to right. At load two the next incoming
link is forced intact. Larger loads are forbidden. -/
def mass : {l : ℕ} → Bool → Pairs l → Bits l → ℕ
  | 0, _, _, _ => 1
  | _+1, s, x, b =>
    let k := load s (x 0) (b 0)
    if k ≤ 2 then wt (b 0) * mass (decide (k=2)) (fun i => x i.succ)
      (fun i => b i.succ)
    else 0

def total {l : ℕ} (s : Bool) (x : Pairs l) := ∑ b, mass s x b
def rows {l : ℕ} (x : Pairs l) := ∏ i, rowWt (x i)

theorem split_sum {α : Type} [Fintype α] {l : ℕ} (f : (Fin (l+1) → α) → ℕ) :
    (∑ x, f x) = ∑ a, ∑ y : Fin l → α, f (Fin.cons a y) := by
  let e := Fin.consEquiv (n := l) (fun _ => α)
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type]
  rfl

theorem step {l : ℕ} (s : Bool) (p : Pair) (x : Pairs l) :
    total s (l := l+1) (Fin.cons p x) =
    ∑ b : Bool, if load s p b ≤ 2 then wt b * total (decide (load s p b = 2)) x else 0 := by
  unfold total
  rw [split_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [mass, Fin.cons_zero, Fin.cons_succ]
  split <;> simp [*, mul_sum]

/-- A positive integer polynomial. Its coefficients give a left
subeigenvector on the four degree-three monomials. -/
def pot (a b : ℕ) :=
  1000000*a^3 + 385036*a^2*b + 49931*a*b^2 + 16910*b^3

theorem certificate (a b : ℕ) :
    41^2 * pot (41*a+6*b) (41*a) + 2*41*6 * pot (41*a) (41*b) + 6^2 * pot (41*b) 0 +
      (460723*a^3 + 9828646*a^2*b + 38900558*a*b^2 + 161412140*b^3) =
        202118086 * pot a b := by
  unfold pot
  ring

theorem local_sum {l : ℕ} (x : Pairs l) :
    (∑ p : Pair, rowWt p * pot (total (l := l+1) false (Fin.cons p x))
      (total (l := l+1) true (Fin.cons p x))) ≤
        202118086 * pot (total false x) (total true x) := by
  refine le_trans ?_ (le_of_eq (certificate (total false x) (total true x)))
  apply le_trans _ (Nat.le_add_right _ _)
  simp [Fintype.sum_prod_type, step, rowWt, wt, load, hits]
  ring_nf
  omega

theorem moment (l : ℕ) :
    (∑ x : Pairs l, rows x * pot (total false x) (total true x)) ≤
      2000000 * 202118086^l := by
  induction l with
  | zero =>
    simp [rows, total, mass, pot]
  | succ l ih =>
    rw [split_sum, sum_comm, pow_succ', mul_left_comm]
    refine le_trans ?_ (Nat.mul_le_mul_left 202118086 ih)
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    have h := Nat.mul_le_mul_left (rows x) (local_sum x)
    rw [mul_sum] at h
    simpa only [rows, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
      mul_assoc, mul_comm, mul_left_comm] using h

theorem cube_bound (l : ℕ) :
    (∑ x : Pairs l, rows x * (total false x)^3) ≤ 2 * 202118086^l := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 1000000 by decide)
  rw [← mul_assoc, mul_sum]
  refine le_trans (sum_le_sum fun x _ => ?_) (moment l)
  rw [mul_left_comm]
  apply Nat.mul_le_mul_left
  unfold pot
  omega

end Intervals
