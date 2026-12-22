module

public import Lemmata.TspBounds.Common.Exposure
public import Lemmata.BoundedIndependence.FixedHost.Rank.Regular

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Explicit bounds on the number of possible small dependencies and
small dense row sets. Both estimates use only the exposure inequality. -/
noncomputable section
namespace TspCount
open Finset FixedHost.Rank
open scoped BigOperators

def multiplier (L : ℕ) := 10000000*L^2

lemma census_nat {L n k : ℕ} (h : multiplier L*k ≤ n) :
    16^k * ((L*n).choose (2*k) * ((3*n).choose (3*k) * (3*k)^(6*k))) ≤ n^(6*k) := by
  have he : (2*(L*n))^2 * (4*(3*n))^3 * (16*27*k) ≤ n^6 := by
    calc
      _ = 2985984*L^2*k * n^5 := by ring
      _ ≤ n * n^5 := by
        apply Nat.mul_le_mul_right
        exact (Nat.mul_le_mul_right k (Nat.mul_le_mul_right (L^2) (by decide : 2985984 ≤ 10000000))).trans h
      _ = _ := by ring
  calc
    _ = ((L*n).choose (2*k)*k^(2*k)) *
        ((3*n).choose (3*k)*(3*k)^(3*k)) * (16*27*k)^k := by
      rw [show 6*k=3*k+3*k by omega,pow_add,mul_pow (16*27),mul_pow 16,
        show 27^k=(3:ℕ)^(3*k) by rw [pow_mul]; norm_num]
      simp only [mul_pow (3:ℕ),pow_mul]; ring
    _ ≤ (2*(L*n))^(2*k) * (4*(3*n))^(3*k) * (16*27*k)^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (Packing.first_count _ _) (Draw.choose_bound _ _))
    _ = ((2*(L*n))^2 * (4*(3*n))^3 * (16*27*k))^k := by rw [pow_mul,pow_mul,mul_pow _ (16*27*k),mul_pow _ ((4*(3*n))^3)]
    _ ≤ (n^6)^k := Nat.pow_le_pow_left he _
    _ = _ := (pow_mul _ _ _).symm

lemma census {L n k : ℕ} (hn : 0 < n) (h : multiplier L*k ≤ n) :
    ((L*n).choose (2*k):ℝ) * ((3*n).choose (3*k) * (((3*k:ℕ):ℝ)/n)^(6*k)) ≤
      (1/16:ℝ)^k := by
  rw [div_pow,div_pow,one_pow,← mul_div_assoc,← mul_div_assoc,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul,mul_comm _ (16^k)]
  exact_mod_cast census_nat h

def constant (L k : ℕ) := (24 * L * k^2)^k

lemma dense_count (L k : ℕ) {n : ℕ} (hn : 0 < n) :
    ((L*n).choose k : ℝ) * ((3*n).choose k * ((2:ℝ)^(k*3) * ((k:ℝ)/n)^(2*k))) ≤ constant L k := by
  rw [div_pow,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ (by positivity)]
  have he : (L*n).choose k * ((3*n).choose k * (2^(k*3) * k^(2*k))) ≤ constant L k * n^(2*k) := by
    refine (Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.mul_le_mul_right _
      (Nat.choose_le_pow _ _))).trans_eq ?_
    unfold constant
    rw [mul_comm k 3,pow_mul 2,pow_mul k,pow_mul n]
    norm_num
    rw [show (24:ℕ) = 3*8 by decide]
    simp only [mul_pow,← pow_mul]
    ring
  exact_mod_cast he

lemma series (d : ℕ) : (∑ i ∈ range d, (1/16:ℝ)^(i+1)) ≤ 1/15 := by
  have h : (∑ i ∈ range d, (1/16:ℝ)^(i+1)) = (1-(1/16:ℝ)^d)/15 := by
    induction d with
    | zero => norm_num
    | succ d ih => rw [sum_range_succ,ih,pow_succ]; ring
  rw [h]
  linarith [show 0 ≤ (1/16:ℝ)^d by positivity]

lemma upperSum {A : Type} (S : Finset A) (f : A → ℝ) {c : ℝ}
    (h : ∀ i ∈ S, f i ≤ c) : (∑ i ∈ S, f i) ≤ (S.card:ℝ)*c := by
  simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h

end TspCount
