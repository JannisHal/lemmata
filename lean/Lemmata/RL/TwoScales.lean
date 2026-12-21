module

public import Lemmata.RL.Independent
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

namespace Lemmata.RL
open MeasureTheory Filter
open scoped Topology
noncomputable section

/-- The order conditions used for two-timescale updates. -/
structure TwoScales (a b : ℕ → ℝ) : Prop where
  slow : RobbinsMonro a
  fast : RobbinsMonro b
  positive : ∀ n, 0 < b n
  ratio : Tendsto (fun n => a n / b n) atTop (𝓝 0)

/-- Concrete nonsummable steps with square-summable tails and vanishing ratio. -/
theorem power_steps {r : ℝ} (hr : 1/2 < r) (hr₁ : r < 1) :
    TwoScales (fun n => 1 / (n + 1 : ℝ)) (fun n => 1 / (n + 1 : ℝ) ^ r) := by
  refine ⟨RobbinsMonro.harmonic, ⟨fun _ => by positivity, ?_, ?_⟩, fun _ => by positivity, ?_⟩
  · apply (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => by positivity)).mp
    have hs := (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)^r) 1).not.mpr
      (Real.summable_one_div_nat_rpow.not.mpr hr₁.not_gt)
    simpa using hs
  · have hs := (summable_nat_add_iff 1).mpr
      (Real.summable_one_div_nat_rpow.mpr (by push_cast; linarith : 1 < r * ((2 : ℕ) : ℝ)))
    simp only [div_pow, one_pow]
    have he (n : ℕ) : (n + 1 : ℝ) ^ (r * ((2 : ℕ) : ℝ)) = ((n + 1 : ℝ) ^ r) ^ 2 :=
      Real.rpow_mul_natCast (by positivity) _ _
    simpa only [Nat.cast_add, Nat.cast_one, he] using hs
  · have ht := (tendsto_rpow_neg_atTop (sub_pos.mpr hr₁)).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    apply ht.congr'
    filter_upwards with n
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, neg_sub,
      Real.rpow_sub (by positivity : 0 < (n : ℝ) + 1), Real.rpow_one, one_div, inv_div_inv]

end
end Lemmata.RL
