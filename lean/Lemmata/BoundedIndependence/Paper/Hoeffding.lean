module

public import Lemmata.BoundedIndependence.LPPCP.Host
public import Lemmata.BoundedIndependence.LPPCP.Bernoulli
public import Mathlib

/-!
# Hoeffding's inequality for finite laws

For a finite law `μ` and a feature with values in `[0,1]`, Hoeffding's lemma (from Mathlib's
sub-Gaussian moment generating functions) bounds the centred exponential moment by `e^{t²/8}`;
for `N` independent draws the exponential moment of the sum factorizes.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset Real MeasureTheory ProbabilityTheory

namespace Paper.Hoeffding
open LPPCP

variable {X : Type} [Fintype X]

/-- **Hoeffding's lemma** for a finite law. -/
theorem lemma_law (μ : Law X) (v : X → ℝ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) (t : ℝ) :
    μ.avg (fun x => exp (t * (v x - μ.avg v))) ≤ exp (t^2 / 8) := by
  classical
  letI : MeasurableSpace X := ⊤
  haveI : MeasurableSingletonClass X := ⟨fun _ => MeasurableSpace.measurableSet_top⟩
  have hsum : ∑ x, ENNReal.ofReal (μ.w x) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => μ.nonneg x), μ.mass, ENNReal.ofReal_one]
  set p := PMF.ofFintype (fun x => ENNReal.ofReal (μ.w x)) hsum
  set ν := p.toMeasure
  have hp (x : X) : (p x).toReal = μ.w x := by
    simp [p, PMF.ofFintype_apply, ENNReal.toReal_ofReal (μ.nonneg x)]
  have hm : AEMeasurable v ν := (measurable_from_top (f := v)).aemeasurable
  have hb : ∀ᵐ x ∂ν, v x ∈ Set.Icc (0:ℝ) 1 := Filter.Eventually.of_forall fun x => hv x
  have hs := hasSubgaussianMGF_of_mem_Icc hm hb
  have hmgf := hs.mgf_le t
  have hint : ν[v] = μ.avg v := by
    simp only [ν]; rw [PMF.integral_eq_sum]; simp [hp, Law.avg]
  have hlhs : mgf (fun x => v x - ν[v]) ν t = μ.avg (fun x => exp (t * (v x - μ.avg v))) := by
    simp only [mgf, hint, ν]; rw [PMF.integral_eq_sum]; simp [hp, Law.avg]
  have hrhs : ((‖(1:ℝ) - 0‖₊ / 2) ^ 2 : NNReal) * t^2 / 2 = t^2 / 8 := by simp; ring
  rw [hlhs] at hmgf
  calc _ ≤ exp (((‖(1:ℝ) - 0‖₊ / 2) ^ 2 : NNReal) * t^2 / 2) := hmgf
    _ = exp (t^2 / 8) := by rw [hrhs]

/-- **The exponential moment of a sum of independent draws.** -/
theorem iid_moment (μ : Law X) (v : X → ℝ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) (N : ℕ) (s t : ℝ) :
    (μ.iid N).avg (fun xs => exp (s * ((∑ i, v (xs i)) - N * (μ.avg v + t)))) ≤
      exp (N * (s^2 / 8 - s * t)) := by
  have he (xs : Fin N → X) : exp (s * ((∑ i, v (xs i)) - N * (μ.avg v + t))) =
      (∏ i, exp (s * (v (xs i) - μ.avg v))) * exp (-(N * (s * t))) := by
    rw [← exp_sum, ← exp_add]; congr 1
    rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  simp only [he]
  have hlin : (μ.iid N).avg (fun xs => (∏ i, exp (s * (v (xs i) - μ.avg v))) *
      exp (-(N * (s * t)))) = (μ.iid N).avg (fun xs => ∏ i, exp (s * (v (xs i) - μ.avg v))) *
      exp (-(N * (s * t))) := by
    simp only [Law.avg, sum_mul]; exact sum_congr rfl fun xs _ => by ring
  rw [hlin, Law.iid_product μ N (fun x => exp (s * (v x - μ.avg v)))]
  have hb := lemma_law μ v hv s
  have h0 : 0 ≤ μ.avg (fun x => exp (s * (v x - μ.avg v))) :=
    sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (exp_pos _).le
  calc μ.avg (fun x => exp (s * (v x - μ.avg v))) ^ N * exp (-(N * (s * t)))
      ≤ exp (s^2 / 8) ^ N * exp (-(N * (s * t))) := by gcongr
    _ = exp (N * (s^2 / 8 - s * t)) := by rw [← exp_nat_mul, ← exp_add]; ring_nf

/-- **Hoeffding's upper tail**: with `s = 4t`, the exponential moment is at most `e^{-2Nt²}`. -/
theorem iid_tail (μ : Law X) (v : X → ℝ) (hv : ∀ x, 0 ≤ v x ∧ v x ≤ 1) (N : ℕ) (t : ℝ) :
    (μ.iid N).avg (fun xs => exp (4 * t * ((∑ i, v (xs i)) - N * (μ.avg v + t)))) ≤
      exp (-(2 * N * t^2)) := by
  refine (iid_moment μ v hv N (4 * t) t).trans (le_of_eq ?_)
  congr 1; ring

end Paper.Hoeffding

end Lemmata.BoundedIndependence
