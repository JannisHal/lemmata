module

public import Lemmata.BoundedIndependence.Method.Blocks
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! **Block versions of Theorem 3.1 and Corollary 3.6 (the paragraph after Corollary 4.4).**
If the matrix of Theorem 3.1 is a sum of matrices `M_i` with positive semidefinite
factorizations of orders `r_i` and a matrix with a nonnegative factorization of size `r₀`,
then `r₀ + ∑ r_i^2` takes the place of the rank: the proof of Proposition 3.5 bounds the
separating functional on each piece. For the slack of a block-diagonal formulation `r₀ = 1`,
by the proof of Corollary 4.4. -/
noncomputable section
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open scoped BigOperators
open Real (exp log)
namespace Method

section Pieces
variable {I X Y ι R₀ : Type} [DecidableEq I] [Fintype I] [Fintype X] [Fintype Y] [Nonempty X]
  [Nonempty Y] [Fintype ι] [Fintype R₀] {r : ι → ℕ} {M : X → Y → ℝ} {Mb : ι → X → Y → ℝ} {Ms : X → Y → ℝ}

/-- The separating functional on a sum of pieces with block factorizations. -/
lemma signed_pieces {φ : X → Cube I} {ψ : Y → Cube I} {d : ℕ} {u : ℝ} (hφ : UniformTo φ (2*d))
    (hψ : UniformTo ψ (2*d)) (hu : 0 < u) (Gb : ∀ i, PSD.Factors (Mb i) (Fin (r i)))
    (Gs : NNFactors Ms R₀) (hsplit : ∀ x y, M x y = ∑ i, Mb i x y + Ms x y)
    (h1 : ∀ x y, M x y ≤ 1) :
    -((54 * ∑ i, (r i : ℝ)^2 + 18 * Fintype.card R₀) * exp (-(speed u * d))) ≤
      signed φ ψ d (rho u) M := by
  have hMb_nn : ∀ i x y, 0 ≤ Mb i x y := fun i x y => by
    rw [(Gb i).value]; exact PSD.pair_nn ((Gb i).left_pos x) ((Gb i).right_pos y)
  have hMs_nn : ∀ x y, 0 ≤ Ms x y := fun x y => by
    rw [Gs.value]; exact sum_nonneg fun k _ => mul_nonneg (Gs.left_nn k x) (Gs.right_nn k y)
  have hMb_le : ∀ i x y, Mb i x y ≤ 1 := fun i x y => by
    have := single_le_sum (fun j _ => hMb_nn j x y) (mem_univ i)
    linarith [h1 x y, hsplit x y, hMs_nn x y]
  have hMs_le : ∀ x y, Ms x y ≤ 1 := fun x y => by
    have := sum_nonneg fun j (_ : j ∈ univ) => hMb_nn j x y
    linarith [h1 x y, hsplit x y]
  have hsum_signed : signed φ ψ d (rho u) M =
      ∑ i, signed φ ψ d (rho u) (Mb i) + signed φ ψ d (rho u) Ms := by
    have e1 : M = fun x y => 1 * (∑ i, Mb i x y) - (-1) * Ms x y := by
      funext x y; rw [hsplit]; ring
    rw [e1, signed_diff, signed_sum]; ring
  have hlow_b : ∀ i, -(54 * exp (-(speed u*d)) * (r i : ℝ)^2) ≤ signed φ ψ d (rho u) (Mb i) := by
    intro i
    have := PSD.factor_test hφ hψ le_rfl hu (Gb i) (hMb_le i)
    simpa [Fintype.card_fin] using this
  have hlow_s : -(2 * (9 * exp (-(speed u*d)))) * (Fintype.card R₀ : ℝ) ≤
      signed φ ψ d (rho u) Ms :=
    Gs.test hMs_le hφ hψ le_rfl (rho_pos u).le (rho_le hu.le) (by positivity)
      (positive_approx hu d)
  have hsumb : -(54 * exp (-(speed u*d)) * ∑ i, (r i : ℝ)^2) ≤
      ∑ i, signed φ ψ d (rho u) (Mb i) := by
    rw [mul_sum, ← sum_neg_distrib]; exact sum_le_sum fun i _ => hlow_b i
  rw [hsum_signed]
  nlinarith

end Pieces

/-- **Theorem 3.1 for block factorizations.** Under the hypotheses of Theorem 3.1
(`Method.rank_lower_bound`), if `M = ∑_i M_i + N`, where `M_i` has a positive semidefinite
factorization of order `r_i` and `N` a nonnegative factorization of size `r₀`, then
`δ exp(c d (1-ρ)^{3/2}) ≤ C (r₀ + ∑ r_i^2)`, with the constants of Theorem 3.1. -/
theorem block_rank_lower_bound :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I X Y : Type} [DecidableEq I] [Fintype I] [Fintype X] [Fintype Y] [Nonempty X]
        [Nonempty Y] (φ : X → Cube I) (ψ : Y → Cube I) (d : ℕ),
        UniformTo φ (2*d) → UniformTo ψ (2*d) →
        ∀ (M : X → Y → ℝ) (F : Y → Rank.Field I), (∀ y, Local.Degree d (F y)) →
        (∀ x y, M x y = F y (φ x)) → (∀ x y, M x y ≤ 1) →
        ∀ s δ : ℝ, 0 < s → s < 1 → (𝔼 y, noise (s^2) (F y) (ψ y)) ≤ -δ →
        ∀ {ι : Type} [Fintype ι] (r : ι → ℕ) (r₀ : ℕ) (Mb : ι → X → Y → ℝ) (Ms : X → Y → ℝ),
          (∀ i, PSD.Factors (Mb i) (Fin (r i))) → NNFactors Ms (Fin r₀) →
          (∀ x y, M x y = ∑ i, Mb i x y + Ms x y) →
          δ * exp (c * d * (1 - s)^(3/2:ℝ)) ≤ C * (r₀ + ∑ i, (r i : ℝ)^2) := by
  refine ⟨κ0, 54, κ0_pos, by norm_num, ?_⟩
  intro I X Y _ _ _ _ _ _ φ ψ d hφ hψ M F hF he h1 s δ hs0 hs1 hn ι _ r r₀ Mb Ms Gb Gs hsplit
  set u := -log s with hu_def
  have hu : 0 < u := neg_log_pos hs0 hs1
  have hrho : rho u = s := rho_neg_log hs0
  have W : Local.Witness φ ψ M d u δ := ⟨h1, F, hF, he, by rw [hrho]; exact hn⟩
  have hdet := W.detects hφ le_rfl
  have hlow := signed_pieces hφ hψ hu Gb Gs hsplit h1
  rw [Fintype.card_fin] at hlow
  have hE : 0 < exp (speed u * d) := Real.exp_pos _
  have hbound : δ * exp (speed u * d) ≤ 54 * (r₀ + ∑ i, (r i : ℝ)^2) := by
    have hk : δ ≤ (54 * ∑ i, (r i : ℝ)^2 + 18 * r₀) * exp (-(speed u * d)) := by linarith
    have hmul := mul_le_mul_of_nonneg_right hk hE.le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    have hs : 0 ≤ ∑ i, (r i : ℝ)^2 := sum_nonneg fun i _ => sq_nonneg _
    have hr : (0:ℝ) ≤ r₀ := Nat.cast_nonneg _
    nlinarith
  have hrate : κ0 * (1 - s)^(3/2:ℝ) ≤ speed u := by rw [← hrho]; exact speed_ge hu
  have hab : κ0 * d * (1 - s)^(3/2:ℝ) = (κ0 * (1 - s)^(3/2:ℝ)) * d := by ring
  rw [hab]
  exact exp_compare hrate (Nat.cast_nonneg d)
    (by have := sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (r i : ℝ); positivity)
    fun _ => hbound

/-- **Corollary 3.6 for block factorizations.** If the shifted Hamming matrix
`ham(φ x, ψ y)/m - η` is a sum of matrices with positive semidefinite factorizations of orders
`r_i` and a matrix with a nonnegative factorization of size `r₀`, then
`η exp(c d η^{3/2}) ≤ C (r₀ + ∑ r_i^2)`, with the constants of Corollary 3.6. -/
theorem block_shifted_distance :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I X Y : Type} [DecidableEq I] [Fintype I] [Nonempty I] [Fintype X] [Fintype Y]
        [Nonempty X] [Nonempty Y] (φ : X → Cube I) (ψ : Y → Cube I) (d : ℕ), 1 ≤ d →
        UniformTo φ (2*d) → UniformTo ψ (2*d) → ∀ η : ℝ, 0 < η → η ≤ 1 →
        ∀ {ι : Type} [Fintype ι] (r : ι → ℕ) (r₀ : ℕ) (Mb : ι → X → Y → ℝ) (Ms : X → Y → ℝ),
          (∀ i, PSD.Factors (Mb i) (Fin (r i))) → NNFactors Ms (Fin r₀) →
          (∀ x y, gap η (φ x) (ψ y) = ∑ i, Mb i x y + Ms x y) →
          η * exp (c * d * η^(3/2:ℝ)) ≤ C * (r₀ + ∑ i, (r i : ℝ)^2) := by
  refine ⟨rate, 108, rate_pos, by norm_num, ?_⟩
  intro I X Y _ _ _ _ _ _ _ φ ψ d hd hφ hψ η hη hη' ι _ r r₀ Mb Ms Gb Gs hsplit
  have hu := duration_pos hη hη'
  have hlow := signed_pieces hφ hψ hu Gb Gs hsplit (fun x y => gap_le_one (φ x) (ψ y) hη.le)
  rw [Fintype.card_fin, rho_duration hη', signed_gap _ hφ hψ le_rfl hd η] at hlow
  have hE : 0 < exp (growth η * d) := Real.exp_pos _
  have hs : 0 ≤ ∑ i, (r i : ℝ)^2 := sum_nonneg fun i _ => sq_nonneg _
  have hr : (0:ℝ) ≤ r₀ := Nat.cast_nonneg _
  have hbound : η * exp (growth η * d) ≤ 108 * (r₀ + ∑ i, (r i : ℝ)^2) := by
    have hk : η ≤ 2 * ((54 * ∑ i, (r i : ℝ)^2 + 18 * r₀) * exp (-(growth η * d))) := by
      unfold growth; nlinarith [sq_nonneg η]
    have hmul := mul_le_mul_of_nonneg_right hk hE.le
    rw [mul_assoc, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    nlinarith
  have hab : rate * d * η^(3/2:ℝ) = (rate * η^(3/2:ℝ)) * d := by ring
  rw [hab]
  refine le_trans ?_ hbound
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (power_gain hη hη') (by positivity))) hη.le

end Method
