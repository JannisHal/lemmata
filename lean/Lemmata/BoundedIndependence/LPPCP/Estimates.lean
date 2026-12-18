module

public import Lemmata.BoundedIndependence.LPPCP.Schwarz
public import Lemmata.BoundedIndependence.LPPCP.Mixed

/-! Combining the two analytic estimates, with integer and real parameters explicit.
No bound on the dimension is required. Constants here are not optimized. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Real
namespace LPPCP
variable {m D l : ℕ} {θ r η : ℝ}

lemma radius_decay (hr : 0 ≤ r) (hr' : r < 1) : radius r ≤ exp (-((1-r)^2/2)) := by
  apply le_trans _ (Real.add_one_le_exp _)
  unfold radius; rw [div_le_iff₀ (by positivity)]
  nlinarith only [mul_nonneg (sq_nonneg (1-r)) (show 0 ≤ 1-r^2 by nlinarith)]

lemma radius_error (hr : 0 ≤ r) (hr' : r < 1) (hD : 8*(l:ℝ) ≤ D*(1-r)^2) :
    radius r ^ (D+1) ≤ (1/16:ℝ)^l := by
  have he : exp (-4) ≤ 1/16 := by
    rw [exp_neg, inv_eq_one_div]
    apply one_div_le_one_div_of_le (by norm_num)
    have h : (2:ℝ) ≤ exp 1 := by linarith [Real.add_one_le_exp 1]
    have h' := pow_le_pow_left₀ (by norm_num) h 4
    rw [← exp_nat_mul] at h'; norm_num at h'; exact h'
  calc
    _ ≤ exp (-((1-r)^2/2)) ^ (D+1) := pow_le_pow_left₀ (radius_nn hr) (radius_decay hr hr') _
    _ ≤ exp (-4)^l := by
      rw [← exp_nat_mul, ← exp_nat_mul, Real.exp_le_exp]; push_cast; nlinarith [sq_nonneg (1-r)]
    _ ≤ _ := pow_le_pow_left₀ (exp_pos _).le he _

/-- Finite version of the square approximation lemma (Lemma 4). -/
theorem square_approx (m : ℕ) (hθ : 0 ≤ θ) (hθ' : θ < 1) (hl : 1 ≤ l)
    (hD : 2^41 * (l:ℝ)^7 ≤ D*(1-θ)^4) :
    SquareApprox m D θ (10*(1/4:ℝ)^l) := by
  let τ := (1-θ)^2 / (2^19*(l:ℝ)^3)
  let r := 1-τ
  have hl' : (1:ℝ) ≤ l := by exact_mod_cast hl
  have ht := sub_pos.mpr hθ'
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ' : τ ≤ 1 := by
    unfold τ; rw [div_le_one (by positivity)]
    nlinarith [one_le_pow₀ (n := 3) hl', sq_nonneg θ]
  have hr : 0 ≤ r := sub_nonneg.mpr hτ'
  have hr' : r < 1 := by unfold r; linarith
  have hC : 1 ≤ 2*blockScale (2*l) θ := by
    unfold blockScale; push_cast; rw [← mul_div_assoc, le_div_iff₀ ht]; linarith
  have hs : (1-r)*(2*(↑(2*l):ℝ))*(2*blockScale (2*l) θ)^2 ≤ 1/32 := by
    apply le_of_eq; unfold r τ blockScale; push_cast
    rw [sub_sub_cancel]; field_simp; ring
  have hd : 8*(l:ℝ) ≤ D*(1-r)^2 := by
    unfold r τ; rw [sub_sub_cancel, div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [hD]
  exact square_of_estimates hθ hθ'.le hr hr'.le hC hs
    (mixed_bound m (by omega : 0 < 2*l) hθ hθ') (noise_approx m D hr hr')
    (pow_nonneg (radius_nn hr) _) (radius_error hr hr' hd) le_rfl

lemma SquareApprox.mono {e ε : ℝ} (h : SquareApprox m D θ e) (he : 0 ≤ e) (he' : e ≤ ε) :
    SquareApprox m D θ ε := by
  intro f hf; obtain ⟨Q,hQ,hq⟩ := h f hf
  exact ⟨Q,hQ,hq.trans (pow_le_pow_left₀ he he' 2)⟩

lemma dyadic_error (hl : 4 ≤ l) : 10*(1/4:ℝ)^l ≤ exp (-(2*((l:ℝ)/4))) := by
  rw [exp_neg, ← one_div, le_div_iff₀ (by positivity),
    show 2*((l:ℝ)/4) = (l:ℝ)*(1/2) by ring, exp_nat_mul]
  have he : exp (1/2) ≤ 2 := by
    have h := add_one_le_exp (-(1/2)); rw [exp_neg] at h
    have h' : (1:ℝ)/2 ≤ (exp (1/2))⁻¹ := by linarith
    rw [← one_div, le_div_iff₀ (by positivity)] at h'; linarith
  have hp := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hl
  have hq := pow_le_pow_left₀ (by positivity : 0 ≤ 1/4*exp (1/2))
    (show 1/4*exp (1/2) ≤ 1/2 by linarith) l
  rw [mul_pow] at hq; norm_num at hp
  linarith only [hp,hq]

lemma square_for_shift (m : ℕ) (hη : 0 < η) (hη' : η ≤ 1) (hl : 4 ≤ l)
    (hD : 2^45*(l:ℝ)^7 ≤ D*η^4) :
    SquareApprox m D (√(1-η)) (exp (-(2*((l:ℝ)/4)))) := by
  have hθ : √(1-η) < 1 := by nlinarith [sq_sqrt (sub_nonneg.mpr hη')]
  have ht : η ≤ 2*(1-√(1-η)) := by
    nlinarith [sq_sqrt (sub_nonneg.mpr hη'), sq_nonneg (1-√(1-η))]
  have hd := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hη.le ht 4) (by positivity : (0:ℝ) ≤ D)
  rw [mul_pow] at hd
  have h := square_approx (l := l) (D := D) m (sqrt_nonneg _) hθ (by omega) (by linarith only [hd,hD])
  exact h.mono (by positivity) (dyadic_error hl)
end LPPCP
