module

public import Lemmata.BoundedIndependence.LPPCP.TSP.LowerBound

/-! Model checks: a finite exact formulation always exists, but at the indicated
fixed approximation factor even an arbitrary polynomial budget fails. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter Real Finset
namespace LPPCP.TSP

/-- The simplex over tours witnesses nonvacuity, with one (free) affine equation.
The point and the inequality system do not depend on the objective. -/
theorem tour_simplex (V : Type) [Fintype V] {α : ℝ} (hα : 1 ≤ α) :
    Finite (Tour V) ∧ Nonempty (ApproxLP V α (Tour V) Unit (Tour V → ℝ)) := by
  classical
  let total : (Tour V → ℝ) →ₗ[ℝ] ℝ := ∑ t, LinearMap.proj t
  let normalize : (Tour V → ℝ) →ᵃ[ℝ] ℝ :=
    ⟨fun z => total z - 1,total,by intro x y; simp [add_sub_assoc]⟩
  let cost (d : Metric12 V) : (Tour V → ℝ) →ₗ[ℝ] ℝ := ∑ t, length d t • LinearMap.proj t
  have ht (z) : total z = ∑ t, z t := by simp [total,LinearMap.sum_apply]
  have hc (d z) : cost d z = ∑ t, length d t * z t := by simp [cost,LinearMap.sum_apply]
  refine ⟨inferInstance,⟨{
    ineq := fun t => (LinearMap.proj t).toAffineMap
    eqn := fun _ => normalize
    point := fun t => Pi.single t 1
    obj := fun d => (cost d).toAffineMap
    feasible := ?_
    satisfies := ?_
    realize := ?_
    approx := ?_ }⟩⟩
  · intro i t; change 0 ≤ (Pi.single t 1 : Tour V → ℝ) i; simp [Pi.single_apply]; split <;> simp
  · intro j t; change total (Pi.single t 1) - 1 = 0; simp [ht,Pi.single_apply]
  · intro d t; change cost d (Pi.single t 1) = _; simp [hc,Pi.single_apply,mul_ite]
  · intro d z hz he
    have hsum : ∑ t, z t = 1 := (ht z).symm.trans (sub_eq_zero.mp (he ()))
    obtain ⟨T,_,hT⟩ := exists_min_image univ (length d) ⟨Tour.someTour _,mem_univ _⟩
    have hp : 0 ≤ length d T := by
      apply sum_nonneg; intro x _; by_cases h : x = T.val x
      · rw [← h,d.diag]
      · exact (d.pos _ _ h).le
    have hb : length d T ≤ cost d z := by
      rw [hc,← mul_one (length d T),← hsum,mul_sum]
      exact sum_le_sum fun t ht => mul_le_mul_of_nonneg_right (hT t ht) (hz t)
    exact ⟨T,hb.trans (le_mul_of_one_le_left (hp.trans hb) hα)⟩

/-- This includes the obstruction to polynomial-size common LP approximation
schemes. Even the exponent and leading constant may be chosen at this accuracy. -/
theorem no_polynomial (C k : ℝ) : ∀ᶠ N : ℕ in atTop,
    ∀ (I J E : Type) [Fintype I] [AddCommGroup E] [Module ℝ E],
      ApproxLP (Fin N) 1.000009 I J E → C*(N:ℝ)^k < Fintype.card I := by
  obtain ⟨c,hc,h⟩ := metric_tsp
  have ht := (tendsto_exp_mul_div_rpow_atTop (7*k) c hc).comp
    ((tendsto_rpow_atTop (show (0:ℝ) < 1/7 by norm_num)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
  filter_upwards [h,ht.eventually (eventually_gt_atTop C),eventually_gt_atTop (0:ℕ)] with N h hC hn
  intro I J E _ _ _ P
  apply lt_of_lt_of_le _ (h 1.000009 (by norm_num) le_rfl I J E P)
  change C < exp (c*(N:ℝ)^(1/7:ℝ)) / ((N:ℝ)^(1/7:ℝ))^(7*k) at hC
  rw [← rpow_mul (by positivity),show (1:ℝ)/7*(7*k) = k by ring] at hC
  exact (lt_div_iff₀ (by positivity)).mp hC
end LPPCP.TSP
