module

public import Lemmata.BoundedIndependence.LPPCP.Host
public import Lemmata.BoundedIndependence.LPPCP.Noise

/-! A distant coset by the first moment method. Use the already normalized product
kernel as an exponential penalty for a small Hamming ball. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Real
namespace LPPCP
variable {n m L : ℕ} {θ δ : ℝ}

lemma dist_symm (x y : Cube m) : dist x y = dist y x := by
  unfold dist; exact sum_congr rfl fun _ _ => by rw [Bool.xor_comm]

private lemma exp_lower (hr : 0 < θ) (hr' : θ < 1) (b c : Bool) :
    exp (θ / (1-θ^2) * (1-θ-2*val (b ^^ c))) ≤ 1 + θ*bit b*bit c := by
  have he (z : ℝ) (hz : 0 < 1+z) : exp (z/(1+z)) ≤ 1+z := by
    have h := add_one_le_exp (-(z/(1+z)))
    rw [exp_neg, show -(z/(1+z))+1 = (1+z)⁻¹ by field_simp; ring] at h
    exact (inv_le_inv₀ hz (exp_pos _)).mp h
  have hp : 0 < 1-θ^2 := by nlinarith
  have h₁ : exp (θ/(1-θ^2)*(1-θ)) ≤ 1+θ := by
    rw [show θ/(1-θ^2)*(1-θ) = θ/(1+θ) by field_simp; ring]; exact he _ (by positivity)
  have h₂ : exp (θ/(1-θ^2)*(1-θ-2)) ≤ 1-θ := by
    have hn : 0 < 1 + -θ := by linarith
    rw [show θ/(1-θ^2)*(1-θ-2) = -θ/(1 + -θ) by field_simp; ring, sub_eq_add_neg]
    exact he _ hn
  cases b <;> cases c <;> norm_num [val, bit] <;> first | exact h₁ | simpa [sub_eq_add_neg] using h₂

lemma kernel_large (hr : 0 < θ) (hr' : θ < 1) (x y : Cube m)
    (hxy : dist x y < (1/2-θ)*m) : exp (m*θ^2) < densityKernel θ x y := by
  let P := fun i => θ/(1-θ^2)*(1-θ-2*val (x i ^^ y i))
  apply lt_of_lt_of_le (b := ∏ i, exp (P i)) _ (prod_le_prod₀ (fun _ _ => (exp_pos _).le)
    (fun _ _ => exp_lower hr hr' _ _))
  rw [← exp_sum, exp_lt_exp]
  unfold P; rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← mul_sum, div_mul_eq_mul_div, lt_div_iff₀ (by nlinarith : 0 < 1-θ^2)]
  unfold dist at hxy
  nlinarith only [mul_lt_mul_of_pos_left hxy hr, show 0 ≤ (m:ℝ)*θ^4 by positivity]

/-- The witness works for any evaluation map on `3n` bits, not only a linear one. -/
theorem far_word (hδ : 0 < δ) (hδ' : δ < 1/2) (hL : 3 ≤ L*(1/2-δ)^2)
    (V : Cube (3*n) → Cube (n*L)) : ∃ b, ∀ z, δ*(n*L:ℕ) ≤ dist b (V z) := by
  let θ := 1/2-δ
  have hθ : 0 < θ := by unfold θ; linarith
  have hθ' : θ < 1 := by unfold θ; linarith
  let F := fun b => ∑ z, densityKernel θ (V z) b
  have he : (U (n*L)).avg F = (2:ℝ)^(3*n) := by
    unfold F; rw [Law.sum]
    simp [kernel_mass]
  have hbound : (2:ℝ)^(3*n) ≤ exp (((n*L:ℕ):ℝ)*θ^2) := by
    apply le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) _)
    rw [← exp_nat_mul, exp_le_exp]; push_cast; unfold θ
    linarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α := ℝ) n)]
  obtain ⟨b,_,hb⟩ := exists_min_image univ F univ_nonempty
  have hb' : F b ≤ (U (n*L)).avg F := by
    simpa using (U (n*L)).mono (f := fun _ => F b) (g := F) (fun y => hb y (mem_univ _))
  refine ⟨b, fun z => ?_⟩
  by_contra! h
  have hs : densityKernel θ (V z) b ≤ F b :=
    single_le_sum (f := fun z => densityKernel θ (V z) b)
      (fun _ _ => kernel_pos hθ.le hθ'.le _ _) (mem_univ z)
  have ht := hs.trans (hb'.trans (he.le.trans hbound))
  apply ht.not_gt (kernel_large hθ hθ' _ _ _)
  rwa [dist_symm, show 1/2-θ = δ by unfold θ; ring]

theorem distant_coset (hδ : 0 < δ) (hδ' : δ < 1/2) (hL : 3 ≤ L*(1/2-δ)^2)
    (A : System (3*n) (n*L)) : ∃ b d, Minimum A b d ∧ δ*(n*L:ℕ) ≤ d := by
  obtain ⟨b,hb⟩ := far_word hδ hδ' hL (eval A)
  obtain ⟨z,_,hz⟩ := exists_min_image univ (fun z => wt (rhs A b z)) univ_nonempty
  exact ⟨b,_,⟨fun y => hz y (mem_univ _),z,rfl⟩,hb z⟩
end LPPCP
