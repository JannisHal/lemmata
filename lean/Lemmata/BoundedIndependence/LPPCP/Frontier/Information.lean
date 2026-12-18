module

public import Lemmata.BoundedIndependence.LPPCP.Basic

/-! Four-input inequality for signed local costs. Inputs are square-root masses,
so the two charges are squared Hellinger distances, without a factor one half.
Nonnegativity is required only after summing all the addresses of one multiplier. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP.Frontier
variable {J : Type} [Fintype J]

private lemma scalar (a c b d : ℝ) (z : Bool) :
    bit z * (c^2-a^2) * (b^2-d^2) ≤ 3*(c-a)^2*(b^2+d^2) + a^2*(b-d)^2 := by
  cases z
  · change 1 * _ * _ ≤ _
    nlinarith only [sq_nonneg (a*(b-d)-(c-a)*(b+d)),sq_nonneg ((c-a)*(b-d)),sq_nonneg ((c-a)*d)]
  · change -1 * _ * _ ≤ _
    nlinarith only [sq_nonneg (a*(b-d)+(c-a)*(b+d)),sq_nonneg ((c-a)*(b-d)),sq_nonneg ((c-a)*b)]

def signed (a : J → ℝ) (b : J → Bool → ℝ) : ℝ :=
  ∑ j, ∑ z, bit z * (a j)^2 * (b j z)^2

def hell (a c : J → ℝ) (b d : J → Bool → ℝ) : ℝ :=
  ∑ j, ∑ z, (a j * b j z - c j * d j z)^2

private lemma paid (a : J → ℝ) (b : J → Bool → ℝ) (B : ℝ) (hb : ∀ j, ∑ z, b j z ^ 2 = B) :
    signed a b ≤ ∑ j, a j ^ 2 * B := by
  apply sum_le_sum; intro j _
  rw [← hb j,mul_sum]
  apply sum_le_sum; intro z _; cases z
  · simp [bit]
  · simp only [bit,ite_true]; nlinarith [sq_nonneg (a j * b j true)]

/-- The nonnegative `00` and `11` expectations may hide cancellations between
addresses, and the `11` array need not itself have bounded total mass. -/
theorem four_point (a c : J → ℝ) (b d : J → Bool → ℝ) {B D : ℝ}
    (hb : ∀ j, ∑ z, b j z ^ 2 = B) (hd : ∀ j, ∑ z, d j z ^ 2 = D)
    (h₀ : 0 ≤ signed a b) (h₁ : 0 ≤ signed c d) :
    signed c b + signed a d - signed a b - signed c d ≤
      20 * (hell a c b b + hell a a b d) := by
  have hx : hell a c b b = ∑ j, (c j - a j)^2 * B := by
    apply sum_congr rfl; intro j _; rw [← hb j,mul_sum]; exact sum_congr rfl fun _ _ => by ring
  have hy : hell a a b d = ∑ j, a j ^ 2 * ∑ z, (b j z - d j z)^2 := by
    apply sum_congr rfl; intro j _; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [hx,hy,← sum_add_distrib,mul_sum]
  by_cases h : D ≤ 4*B
  · unfold signed; rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
    apply sum_le_sum; intro j _
    rw [← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
    have he := sum_le_sum (s := univ) (fun z _ => scalar (a j) (c j) (b j z) (d j z) z)
    simp only [sum_add_distrib,← mul_sum,hb,hd] at he
    have H : 0 ≤ B := by rw [← hb j]; exact sum_nonneg fun _ _ => sq_nonneg _
    have H' : 0 ≤ a j ^ 2 * ∑ z, (b j z - d j z)^2 := by positivity
    apply le_trans (b := ∑ z, bit z * (c j ^ 2 - a j ^ 2) * (b j z ^ 2 - d j z ^ 2))
    · exact le_of_eq (sum_congr rfl fun _ _ => by ring)
    apply he.trans
    nlinarith only [mul_nonneg (sq_nonneg (c j - a j)) H,H',
      mul_le_mul_of_nonneg_left h (sq_nonneg (c j - a j))]
  · apply le_trans (b := (∑ j, c j ^ 2 * B) + ∑ j, a j ^ 2 * D)
    · linarith only [paid c b B hb,paid a d D hd,h₀,h₁]
    rw [← sum_add_distrib]; apply sum_le_sum; intro j _
    have hi : D ≤ 2*B + 2 * ∑ z, (b j z - d j z)^2 := by
      rw [← hb j,← hd j,mul_sum,mul_sum,← sum_add_distrib]
      exact sum_le_sum fun z _ => by nlinarith [sq_nonneg (2*b j z - d j z)]
    have H : 0 ≤ B := by rw [← hb j]; exact sum_nonneg fun _ _ => sq_nonneg _
    have hX : 0 ≤ (c j - a j)^2 * B := by positivity
    have hY : 0 ≤ a j ^ 2 * ∑ z, (b j z - d j z)^2 := by positivity
    nlinarith only [hX,hY,mul_le_mul_of_nonneg_left (le_of_not_ge h) (sq_nonneg (a j)),
      mul_le_mul_of_nonneg_left hi (sq_nonneg (a j)),mul_nonneg (sq_nonneg (c j - 2*a j)) H]
end LPPCP.Frontier
