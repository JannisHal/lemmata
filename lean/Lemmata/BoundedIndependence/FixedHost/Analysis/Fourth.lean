module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Polynomial
public import Lemmata.BoundedIndependence.FixedHost.Analysis.Clock
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset Metric
namespace Fourth

open scoped InnerProductSpace

variable {I E : Type} [DecidableEq I] [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

lemma point_product (f g : E) :
    (‖f‖^2 - ‖g‖^2)^2 ≤ ‖f-g‖^2 * ‖f+g‖^2 := by
  rw [norm_sub_sq (𝕜 := ℂ),norm_add_sq (𝕜 := ℂ),RCLike.re_to_complex]
  have h := (Complex.abs_re_le_norm (⟪f,g⟫_ℂ)).trans (norm_inner_le_norm f g)
  have he := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs,mul_pow] at he
  linarith

lemma total_product (F G : Space I E) :
    (∑ x, (power F x - power G x)^2) ≤ (‖F-G‖ * ‖F+G‖)^2 := by
  have hh (x : Cube I) : (power F x - power G x)^2 ≤ ‖(F-G) x‖^2 * ‖(F+G) x‖^2 :=
    point_product _ _
  refine (sum_le_sum (s := univ) (fun x _ => hh x)).trans ?_
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Cube I))
    (fun x => ‖(F-G) x‖^2) (fun x => ‖(F+G) x‖^2)
  have he (r : ℝ) : (r^2)^2 = r^4 := by ring
  simp only [he,← pow_four] at h
  have hp := sq_nonneg (‖F-G‖ * ‖F+G‖)
  exact (pow_le_pow_iff_left₀ (sum_nonneg fun _ _ => by positivity) hp
    (by decide : 2 ≠ 0)).mp (by rwa [he,mul_pow])

lemma len_product (F G H : Space I E) {e : ℝ} (he : 0 ≤ e)
    (hh : ‖F-G‖*‖F+G‖ ≤ e*‖H‖^2) :
    len (fun x => power F x - power G x) ≤ e * len (power H) := by
  apply (pow_le_pow_iff_left₀ (len_nn _) (mul_nonneg he (len_nn _)) (by decide : 2 ≠ 0)).mp
  rw [len_sq,mul_pow,len_sq,square,square,Fintype.expect_eq_sum_div_card,
    Fintype.expect_eq_sum_div_card,← mul_div_assoc]
  refine div_le_div_of_nonneg_right ((total_product F G).trans ?_) (Nat.cast_nonneg _)
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans ?_
  rw [mul_pow,← pow_mul,show 2*2=4 by decide,pow_four]
  exact le_of_eq (congrArg (e^2 * ·) (sum_congr rfl fun x _ => by rw [power,← pow_mul]))

lemma relative_error (F G H : Space I E) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hf : ‖F‖ ≤ ‖H‖) (h : ‖F-G‖ ≤ 2*t*‖H‖) :
    len (fun x => power F x - power G x) ≤ 8*t * len (power H) := by
  have hg : ‖G‖ ≤ 3 * ‖H‖ := by
    have hh := norm_sub_norm_le G F
    rw [norm_sub_rev G F] at hh
    nlinarith [norm_nonneg H]
  have hs : ‖F+G‖ ≤ 4*‖H‖ := (norm_add_le _ _).trans (by linarith)
  apply len_product _ _ _ (by positivity)
  exact (mul_le_mul h hs (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

lemma approximate_power [FiniteDimensional ℂ E] (c : Finset I → E)
    (d D : ℕ) (hd : 2*d ≤ D) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ a : Finset I → ℝ, (∀ x, 0 ≤ poly D a x) ∧
      len (fun x => power (output c (s:ℂ)) x - poly D a x) ≤
        8*(1-gain s)^(d+1) * len (power (output c 1)) := by
  obtain ⟨P,hP,hE⟩ := fourth_approx c d D hd hs hs'
  refine ⟨coeff id (power P),?_,?_⟩
  · rw [hP]
    exact fun x => sq_nonneg _
  · rw [hP]
    have ha : 0 ≤ 1-gain s := (sub_pos.mpr (gain_lt hs hs')).le
    have hz : Lens (s:ℂ) := by
      simp only [Lens,Complex.norm_real,Real.norm_of_nonneg hs.le,Complex.ofReal_im]
      constructor <;> nlinarith [sq_nonneg (1-s^2)]
    exact relative_error _ _ _ (pow_nonneg ha _) (pow_le_one₀ ha (by linarith [gain_pos hs hs']))
      (contract c hz) hE

end Fourth
end FixedHost.Rank
