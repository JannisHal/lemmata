module

public import Lemmata.BoundedIndependence.LPPCP.Lens
public import Mathlib.Analysis.Normed.Lp.PiLp

/-! Complex noise, Part II: tensorizing the two-point inequality. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Complex
namespace LPPCP
variable {m : ℕ}

/-- Complex noise on a subset of the coordinates, expanded on a real input. -/
def partialNoise (A : Mask m) (w : ℂ) (f : Cube m → ℝ) (x : Cube m) : ℂ :=
  ∑ S, w^(A ∩ S).card * (↑(hat f S * chi S x) : ℂ)

lemma partialNoise_empty (w : ℂ) (f : Cube m → ℝ) (x : Cube m) :
    partialNoise ∅ w f x = (f x:ℂ) := by
  have h := congrFun (inversion f) x
  simp only [series, all_levels] at h
  simpa [partialNoise] using congrArg Complex.ofReal h

lemma partialNoise_real (r : ℝ) (f : Cube m → ℝ) (x : Cube m) :
    partialNoise univ (r:ℂ) f x = (noise r f x : ℂ) := by
  simp [partialNoise, noise, series, mul_assoc]

private lemma partial_insert {A : Mask m} {i : Fin m} (hi : i ∉ A) (w : ℂ)
    (f : Cube m → ℝ) (x : Cube m) :
    partialNoise (insert i A) w f x =
      (partialNoise A w f x + partialNoise A w f (flip i x))/2 +
      w * ((partialNoise A w f x - partialNoise A w f (flip i x))/2) := by
  simp only [partialNoise, ← sum_add_distrib, ← sum_sub_distrib, sum_div, mul_sum]
  apply sum_congr rfl; intro S _
  by_cases hs : i ∈ S
  · have hn : i ∉ A ∩ S := fun h => hi (mem_inter.mp h).1
    rw [insert_inter_of_mem hs, card_insert_of_notMem hn, pow_succ, chi_flip, ite_eq_left hs]
    push_cast; ring
  · rw [insert_inter_of_notMem hs, chi_flip, ite_eq_right hs]; ring

lemma partial_contract_of (w : ℂ)
    (hw : ∀ a b : ℂ, ‖a+w*b‖^4 + ‖a-w*b‖^4 ≤ ‖a+b‖^4 + ‖a-b‖^4)
    (f : Cube m → ℝ) (A : Mask m) :
    (∑ x, ‖partialNoise A w f x‖^4) ≤ ∑ x, f x ^ 4 := by
  induction A using Finset.induction_on with
  | empty =>
    apply sum_le_sum; intro x _
    rw [partialNoise_empty, norm_real, Real.norm_eq_abs, show 4 = 2*2 by rfl, pow_mul, pow_mul, sq_abs]
  | @insert i A hi ih =>
    let F := partialNoise A w f
    let G := partialNoise (insert i A) w f
    have he (x : Cube m) : ‖G x‖^4 + ‖G (flip i x)‖^4 ≤ ‖F x‖^4 + ‖F (flip i x)‖^4 := by
      let a := (F x + F (flip i x))/2
      let b := (F x - F (flip i x))/2
      have hx : G x = a+w*b := partial_insert hi w f x
      have hy : G (flip i x) = a-w*b := by
        unfold G a b F; rw [partial_insert hi, flip_flip]; ring
      have hx' : a+b = F x := by unfold a b; ring
      have hy' : a-b = F (flip i x) := by unfold a b; ring
      rw [hx, hy]; exact (hw a b).trans_eq (by rw [hx', hy'])
    have h := sum_le_sum (s := univ) (fun x _ => he x)
    have hflip (H : Cube m → ℂ) : (∑ x, ‖H (flip i x)‖^4) = ∑ x, ‖H x‖^4 :=
      Fintype.sum_equiv ⟨flip i, flip i, flip_flip i, flip_flip i⟩ _ _ fun _ => rfl
    rw [sum_add_distrib, sum_add_distrib, hflip, hflip] at h
    exact le_trans (show (∑ x, ‖G x‖^4) ≤ ∑ x, ‖F x‖^4 by linarith only [h]) ih

lemma partial_contract (w : ℂ) (hw : 2*|w.im| ≤ 1 - normSq w) (f : Cube m → ℝ) (A : Mask m) :
    (∑ x, ‖partialNoise A w f x‖^4) ≤ ∑ x, f x ^ 4 :=
  partial_contract_of w (complex_two_point w hw) f A

abbrev Fourth (m : ℕ) := PiLp 4 (fun _ : Cube m => ℂ)
instance fourthFact : Fact ((1 : ENNReal) ≤ 4) := ⟨by norm_num⟩

lemma fourth_norm (x : Fourth m) : ‖x‖^4 = ∑ i, ‖x i‖^4 := by
  have h := PiLp.norm_eq_sum (p := 4) (by norm_num) x
  norm_num at h
  rw [h, ← Real.rpow_natCast _ 4]
  push_cast
  rw [one_div, Real.rpow_inv_rpow (by positivity) (by norm_num)]

/-- A single complex Fourier summand, with the input coefficient already included. -/
def term (f : Cube m → ℝ) (S : Mask m) : Fourth m :=
  WithLp.toLp 4 (fun x => (↑(hat f S * chi S x) : ℂ))

def cnoise (f : Cube m → ℝ) (w : ℂ) : Fourth m := ∑ S, w^S.card • term f S

lemma cnoise_apply (f : Cube m → ℝ) (w : ℂ) (x : Cube m) :
    cnoise f w x = partialNoise univ w f x := by
  let p := PiLp.proj 4 (𝕜 := ℂ) (fun _ : Cube m => ℂ) x
  change p (∑ S, w^S.card • term f S) = _
  rw [map_sum]; simp only [map_smul, smul_eq_mul, partialNoise, univ_inter]; rfl

lemma cnoise_contract (f : Cube m → ℝ) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖cnoise f (lens z)‖^4 ≤ ∑ x, f x ^ 4 := by
  rw [fourth_norm]; simp_rw [cnoise_apply]; exact partial_contract _ (lens_region hz) _ _
end LPPCP
