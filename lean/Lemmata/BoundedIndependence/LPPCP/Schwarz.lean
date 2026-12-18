module

public import Lemmata.BoundedIndependence.LPPCP.ComplexNoise
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Complex noise, Part III: apply the high-order Schwarz lemma in the quotient by
low-degree polynomials. This avoids vector-valued Taylor coefficients and the geometric
series prefactor. In finite dimension the quotient distance is attained. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Metric Asymptotics Filter
open scoped Topology
namespace LPPCP
variable {m D : ℕ}

def lowSpace (m D : ℕ) : Submodule ℂ (Fourth m) where
  carrier := {x | Low D (fun i => (x i).re) ∧ Low D (fun i => (x i).im)}
  zero_mem' := ⟨Poly.const 0, Poly.const 0⟩
  add_mem' {_x _y} hx hy := ⟨hx.1.add hy.1, hx.2.add hy.2⟩
  smul_mem' a x hx := by
    change Low D (fun i => (a * x i).re) ∧ Low D (fun i => (a * x i).im)
    simp only [Complex.mul_re, Complex.mul_im]
    exact ⟨(hx.1.scale a.re).sub (hx.2.scale a.im), (hx.2.scale a.re).add (hx.1.scale a.im)⟩

lemma term_mem (f : Cube m → ℝ) (S : Mask m) (hS : S.card ≤ D) : term f S ∈ lowSpace m D :=
  ⟨(Poly.char S (subset_univ _) hS).scale (hat f S), Poly.const 0⟩

private lemma order_term {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : ℂ → ℂ} (h₀ : φ 0 = 0) (hd : DifferentiableAt ℂ φ 0)
    (v : E) (j : ℕ) (hv : j ≤ D → v = 0) :
    (fun z : ℂ => φ z ^ j • v) =o[𝓝 0] fun z => ‖z‖^D := by
  by_cases hj : j ≤ D
  · simp only [hv hj, smul_zero]; exact isLittleO_zero _ _
  have he : φ =O[𝓝 (0:ℂ)] (fun z => z) := by simpa [h₀] using hd.isBigO_sub
  have h := (he.pow j).trans_isLittleO (isLittleO_pow_pow (not_le.mp hj))
  apply IsLittleO.of_norm_left
  simpa only [norm_smul, norm_pow, mul_comm ‖v‖] using h.norm_right.norm_left.const_mul_left ‖v‖

/-- The order-D zero in the quotient converts the disk contraction into exponential
approximation in the *same* norm, without a dimension-dependent constant. -/
lemma quotient_schwarz_map {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : ℂ → ℂ} (zero : φ 0 = 0) (diff : ∀ {w}, ‖w‖ < 1 → DifferentiableAt ℂ φ w)
    (S : Submodule ℂ E) [IsClosed (S : Set E)] {ι : Type} [Fintype ι]
    (j : ι → ℕ) (v : ι → E) (hv : ∀ i, j i ≤ D → v i ∈ S) {B : ℝ}
    (hb : ∀ z : ℂ, ‖z‖ < 1 → ‖∑ i, φ z ^ j i • v i‖ ≤ B)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ‖S.mkQ (∑ i, φ z ^ j i • v i)‖ ≤ B * ‖z‖^(D+1) := by
  let F := fun w : ℂ => ∑ i, φ w ^ j i • S.mkQ (v i)
  have he (w) : S.mkQ (∑ i, φ w ^ j i • v i) = F w := by simp [F, map_sum]
  have hn (i) (hi : j i ≤ D) : S.mkQ (v i) = 0 := (Submodule.Quotient.mk_eq_zero S).mpr (hv i hi)
  have h₀ : F 0 = 0 := by
    apply sum_eq_zero; intro i _
    by_cases h : j i = 0
    · rw [hn i (by omega), smul_zero]
    · rw [zero, zero_pow h, zero_smul]
  have hd : DifferentiableOn ℂ F (ball 0 1) := by
    intro w hw
    have hl := diff (w := w) (by simpa using hw)
    apply DifferentiableAt.differentiableWithinAt
    unfold F
    exact DifferentiableAt.fun_sum fun i _ => (hl.pow (j i)).smul (differentiableAt_const (S.mkQ (v i)))
  have hmap : Set.MapsTo F (ball 0 1) (closedBall (F 0) B) := by
    intro w hw
    rw [mem_closedBall, h₀, dist_zero_right, ← he]
    exact (Submodule.Quotient.norm_mk_le S _).trans (hb w (by simpa using hw))
  have ho : (fun w => F w - F 0) =o[𝓝 (0:ℂ)] fun w => ‖w-0‖^D := by
    simp only [h₀, sub_zero, F]
    exact IsLittleO.fun_sum fun i _ => order_term zero (diff (by simp)) _ _ (hn i)
  simpa only [he, h₀, dist_zero_right, div_one] using
    Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hd hmap ho hz

lemma quotient_schwarz {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (S : Submodule ℂ E) [IsClosed (S : Set E)] {ι : Type} [Fintype ι]
    (j : ι → ℕ) (v : ι → E) (hv : ∀ i, j i ≤ D → v i ∈ S) {B : ℝ}
    (hb : ∀ z : ℂ, ‖z‖ < 1 → ‖∑ i, lens z ^ j i • v i‖ ≤ B)
    {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) :
    ‖S.mkQ (∑ i, lens z ^ j i • v i)‖ ≤ B * ‖z‖^(D+1) :=
  quotient_schwarz_map lens_zero lens_diff S j v hv hb hz

private lemma best {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (S : Submodule ℂ E) (x : E) : ∃ y ∈ S, ‖x - y‖ = ‖S.mkQ x‖ := by
  have : ProperSpace E := FiniteDimensional.proper ℂ E
  obtain ⟨y,hy,he⟩ := S.closed_of_finiteDimensional.exists_infDist_eq_dist
    (show (S : Set E).Nonempty from ⟨0, S.zero_mem⟩) x
  refine ⟨y,hy,?_⟩
  rw [← dist_eq_norm_sub, ← he]
  exact (QuotientAddGroup.norm_mk (S := S.toAddSubgroup) x).symm

/-- Apply the quotient estimate with any analytic disk in the contraction region. -/
theorem noise_approx_map (m D : ℕ) {r t : ℝ} {φ : ℂ → ℂ} (zero : φ 0 = 0)
    (diff : ∀ {w}, ‖w‖ < 1 → DifferentiableAt ℂ φ w)
    (contract : ∀ (f : Cube m → ℝ) {z : ℂ}, ‖z‖ < 1 → ‖cnoise f (φ z)‖^4 ≤ ∑ x, f x ^ 4)
    (ht : 0 ≤ t) (ht' : (t : ℂ) ∈ ball (0:ℂ) 1) (heval : φ t = (r : ℂ)) :
    NoiseApprox m D r (t ^ (D+1)) := by
  intro f
  let S := lowSpace m D
  have : IsClosed (S : Set (Fourth m)) := S.closed_of_finiteDimensional
  let B := Real.sqrt (Real.sqrt (∑ x, f x ^ 4))
  have hB : B ^ 4 = ∑ x, f x ^ 4 := by
    unfold B; rw [show 4 = 2*2 by rfl, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _),
      Real.sq_sqrt (show 0 ≤ ∑ x, f x ^ 4 from sum_nonneg fun _ _ => by positivity)]
  have hb (z : ℂ) (hz : ‖z‖ < 1) : ‖cnoise f (φ z)‖ ≤ B := by
    have h := contract f hz
    rw [← hB] at h
    exact le_of_pow_le_pow_left₀ (by decide : 4 ≠ 0) (by unfold B; positivity) h
  have h := quotient_schwarz_map zero diff S (fun J : Mask m => J.card) (term f) (D := D)
    (term_mem f) hb ht'
  rw [heval, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht] at h
  obtain ⟨y,hy,he⟩ := best S (cnoise f ↑r)
  have h₁ : ‖cnoise f ↑r - y‖^4 ≤ (t ^ (D+1))^4 * ∑ x, f x ^ 4 := by
    rw [he, ← hB, ← mul_pow, mul_comm _ B]
    exact pow_le_pow_left₀ (norm_nonneg _) h _
  rw [fourth_norm] at h₁
  refine ⟨fun x => (y x).re, hy.1, ?_⟩
  have h₂ : (∑ x, (noise r f x - (y x).re)^4) ≤ ∑ x, ‖(cnoise f ↑r - y) x‖^4 := by
    apply sum_le_sum; intro x _
    have hp := Complex.abs_re_le_norm ((cnoise f ↑r - y) x)
    change |(cnoise f ↑r x - y x).re| ≤ _ at hp
    rw [cnoise_apply, partialNoise_real, Complex.sub_re, Complex.ofReal_re] at hp
    simpa only [show 4 = 2*2 by rfl, pow_mul, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hp 4
  unfold U Law.avg Law.uniform
  simp only [← mul_sum]
  rw [mul_left_comm ((t ^ (D+1))^4)]
  exact mul_le_mul_of_nonneg_left (h₂.trans h₁) (by positivity)

/-- Lemma 7, with the stronger error `(2r/(1+r²))^(D+1)`. -/
theorem noise_approx (m D : ℕ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    NoiseApprox m D r (radius r ^ (D+1)) :=
  noise_approx_map m D lens_zero lens_diff cnoise_contract (radius_nn hr)
    (radius_mem hr hr') (lens_radius hr hr')
end LPPCP
