module

public import Lemmata.BoundedIndependence.LPPCP.Envelope
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

/-! Completing Lemma 6 by integration. We pair the entire layer with a fixed vector
before integrating. All integrability assertions are over scalar functions. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open MeasureTheory Real
namespace LPPCP
variable {k m : ℕ} {u : Cube m → ℝ} {θ : ℝ}

lemma envelope_integral : (∫ s in Set.Ioi (0:ℝ), envelope s) = 3 := by
  have h₁ : (∫ s in Set.Ioc (0:ℝ) 1, envelope s) = 2 := by
    have he : Set.EqOn envelope (fun s => s^(-(1/2):ℝ)) (Set.Ioc 0 1) :=
      fun _ hs => ite_eq_left hs.2
    rw [setIntegral_congr_fun measurableSet_Ioc he, ← intervalIntegral.integral_of_le zero_le_one,
      integral_rpow (Or.inl (by norm_num)), zero_rpow (by norm_num)]
    norm_num
  have h₂ : (∫ s in Set.Ioi (1:ℝ), envelope s) = 1 := by
    have he : Set.EqOn envelope (fun s => s^(-2:ℝ)) (Set.Ioi 1) :=
      fun _ hs => ite_eq_right (not_le.mpr hs)
    rw [setIntegral_congr_fun measurableSet_Ioi he, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
    norm_num
  have hi : IntegrableOn envelope (Set.Ioc 0 1) := by
    by_contra hn; rw [integral_undef hn] at h₁; norm_num at h₁
  have hj : IntegrableOn envelope (Set.Ioi 1) := by
    by_contra hn; rw [integral_undef hn] at h₂; norm_num at h₂
  rw [← Set.Ioc_union_Ioi_eq_Ioi (show (0:ℝ) ≤ 1 by norm_num),
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hi hj, h₁, h₂]; norm_num

private def frac (u : Cube m → ℝ) (s : ℝ) (x : Cube m) := u x / (s^2 + u x)

private lemma frac_integral (hu : ∀ x, 0 ≤ u x) (x : Cube m) :
    IntegrableOn (fun s => frac u s x) (Set.Ioi 0) ∧
      (∫ s in Set.Ioi (0:ℝ), frac u s x) = π/2 * √(u x) := by
  rcases (hu x).eq_or_lt with he|hp
  · simp [frac, ← he]
  have he : (∫ s in Set.Ioi (0:ℝ), frac u s x) = π/2 * √(u x) := by
    have hid (s : ℝ) : frac u s x = (1 + ((√(u x))⁻¹*s)^2)⁻¹ := by
      unfold frac; rw [mul_pow, inv_pow, sq_sqrt hp.le]; field_simp; ring
    simp_rw [hid]
    rw [integral_comp_mul_left_Ioi (fun s : ℝ => (1+s^2)⁻¹) 0 (inv_pos.mpr (sqrt_pos_of_pos hp)),
      mul_zero, integral_Ioi_inv_one_add_sq, arctan_zero, inv_inv, smul_eq_mul]; ring
  refine ⟨?_,he⟩
  by_contra hn; rw [integral_undef hn] at he
  have : 0 < π/2 * √(u x) := by positivity
  linarith

private lemma diff_integral (hu : ∀ x, 0 ≤ u x) (S : Mask m) (x : Cube m) :
    IntegrableOn (fun s => diff S (frac u s) x) (Set.Ioi 0) ∧
      (∫ s in Set.Ioi (0:ℝ), diff S (frac u s) x) = π/2 * diff S (fun z => √(u z)) x := by
  induction S using Finset.induction_on generalizing x with
  | empty => simp only [diff_empty]; exact frac_integral hu x
  | @insert i S _ ih =>
    obtain ⟨ha, he⟩ := ih x
    obtain ⟨hb, hf⟩ := ih (flip i x)
    simp only [diff_insert]
    constructor
    · exact (Integrable.sub ha hb).div_const 2
    · rw [integral_div, integral_sub ha hb, he, hf]; ring

private lemma compare_layer (hu : ∀ x, 0 ≤ u x) (x : Cube m) (hk : 0 < k)
    {B : ℝ} (hb : 0 ≤ B)
    (h : ∀ s : ℝ, 0 < s →
      ∑ S ∈ Finset.powersetCard k (Finset.univ : Mask m), diff S (resolvent s u) x ^ 2 ≤
        (B * envelope s)^2) :
    ∑ S ∈ Finset.powersetCard k (Finset.univ : Mask m), diff S (fun z => √(u z)) x ^ 2 ≤ (2*B)^2 := by
  let E := Finset.powersetCard k (Finset.univ : Mask m)
  let c := fun S => diff S (fun z => √(u z)) x
  let N := √(∑ S ∈ E, c S ^ 2)
  let F := fun S s => c S * diff S (frac u s) x
  have hn : 0 ≤ N := sqrt_nonneg _
  have hn' : N^2 = ∑ S ∈ E, c S ^ 2 := sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hI : ∀ S ∈ E, Integrable (F S) (volume.restrict (Set.Ioi 0)) :=
    fun S _ => Integrable.const_mul (diff_integral hu S x).1 _
  have hJ : Integrable envelope (volume.restrict (Set.Ioi 0)) := by
    by_contra h; have := envelope_integral; rw [integral_undef h] at this; norm_num at this
  have hp (s : ℝ) (hs : 0 < s) : ∑ S ∈ E, F S s ≤ (N*B)*envelope s := by
    have he : frac u s = fun y => 1 - resolvent s u y := by
      funext y; unfold frac resolvent
      have : 0 < s^2+u y := add_pos_of_pos_of_nonneg (by positivity) (hu y)
      field_simp; ring
    have ha : (∑ S ∈ E, diff S (frac u s) x ^ 2) ≤ (B * envelope s)^2 := by
      apply le_trans _ (h s hs); apply Finset.sum_le_sum; intro S hS
      have hne : S ≠ ∅ := by
        intro h0; have := (Finset.mem_powersetCard.mp hS).2; simp [h0] at this; omega
      rw [he, diff_sub, diff_const, ite_eq_right hne, zero_sub, neg_sq]
    have hc := Finset.sum_mul_sq_le_sq_mul_sq E c (fun S => diff S (frac u s) x)
    rw [← hn'] at hc
    have he' := hc.trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
    rw [← mul_pow, ← mul_assoc] at he'
    exact le_of_sq_le_sq he' (mul_nonneg (mul_nonneg hn hb) (envelope_pos hs).le)
  have hc := setIntegral_mono_on (integrable_finsetSum E hI) (hJ.const_mul (N*B)) measurableSet_Ioi hp
  rw [integral_const_mul, envelope_integral, integral_finsetSum E hI] at hc
  have he : (∑ S ∈ E, ∫ s in Set.Ioi (0:ℝ), F S s) = π/2 * N^2 := by
    rw [hn', Finset.mul_sum]; apply Finset.sum_congr rfl; intro S _
    unfold F c; rw [integral_const_mul, (diff_integral hu S x).2]; ring
  rw [he] at hc
  have hle : N ≤ 2*B := by
    by_contra! hlt
    nlinarith only [hc, mul_le_mul_of_nonneg_right pi_gt_three.le (sq_nonneg N),
      mul_lt_mul_of_pos_right hlt (by linarith : 0 < N)]
  rw [← show N^2 = ∑ S ∈ E, diff S (fun z => √(u z)) x ^ 2 from hn']
  exact pow_le_pow_left₀ hn hle 2

/-- Lemma 6 with an explicit (non-optimized) constant. No lower bound on `noise θ h`
is needed, including in the case where the input vanishes identically. -/
theorem mixed_bound (m : ℕ) (hk : 0 < k) (hθ : 0 ≤ θ) (hθ' : θ < 1) :
    MixedBound m k θ (2 * blockScale k θ) := by
  intro h hh x
  have hs : 0 ≤ blockScale k θ := by unfold blockScale; have := sub_pos.mpr hθ'; positivity
  have ht := compare_layer (fun y => (noise_bounds hθ hθ'.le hh y).1) x hk (pow_nonneg hs k)
    (fun s hp => resolvent_layer hk hp hθ hθ' hh x)
  apply ht.trans
  rw [Nat.mul_comm 2 k, pow_mul, mul_pow (2:ℝ) (blockScale k θ)]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (by simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ k from hk)) (by positivity)) 2
end LPPCP
