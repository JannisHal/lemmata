module

public import Lemmata.RL.Adaptive
public import Lemmata.RL.Envelope

@[expose] public section

/-!
Projected stochastic gradient steps with one finite observation per step. The conditional
law of the observation may depend on the current point. The sampled direction is unbiased
for twice the field of a `ProjectedLoss`, that is for the negative gradient.
-/

namespace Lemmata.RL
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology
noncomputable section

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace ProjectedLoss
variable (P : ProjectedLoss H)

lemma Γ_mem (u : H) : P.Γ u ∈ P.C := (P.nearest u).1

lemma exists_radius : ∃ R, 0 ≤ R ∧ ∀ y ∈ P.C, ‖y‖ ≤ R := by
  obtain ⟨R, hR⟩ := P.compact.isBounded.exists_norm_le
  obtain ⟨y, hy⟩ := P.ne
  exact ⟨R, (norm_nonneg y).trans (hR y hy), hR⟩

variable {J Ω : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {ℱ : Filtration ℕ mΩ}

/-- Projected stochastic gradient descent with adaptive finite sampling approaches the
stationary set almost surely. The direction `G` is bounded on the feasible set and its
conditional mean is twice the field, the negative gradient. -/
theorem sampled_approach {X : ℕ → Ω → J} {x : ℕ → Ω → H} {p : ℕ → H → J → ℝ}
    {G : H → J → H} {a : ℕ → ℝ} (ha : RobbinsMonro a) {B : ℝ}
    (hrun : SampleRun X x (fun n y j => P.Γ (y + a n • G y j)))
    (hs : SampleRun.AdaptiveLaw ℙ ℱ p x X) (hp : ∀ n, ∀ y ∈ P.C, IsProbabilityRow (p n y))
    (h0 : ∀ ω, x 0 ω ∈ P.C) (hG : ∀ y ∈ P.C, ∀ j, ‖G y j‖ ≤ B)
    (hmean : ∀ n, ∀ y ∈ P.C, ∑ j, p n y j • G y j = (2 : ℝ) • P.field y) :
    ∀ᵐ ω ∂ℙ, ∀ ε > 0, ∀ᶠ n in atTop, ∃ y, P.Stationary y ∧ ‖x n ω - y‖ < ε := by
  have hmem : ∀ n ω, x n ω ∈ P.C := by
    intro n ω
    cases n with
    | zero => exact h0 ω
    | succ n => rw [hrun.update]; exact P.Γ_mem _
  obtain ⟨R, hR0, hR⟩ := P.exists_radius
  obtain ⟨B', hB'def⟩ : ∃ B', B' = max B 0 := ⟨_, rfl⟩
  have hB' : 0 ≤ B' := hB'def ▸ le_max_right _ _
  have hG' : ∀ y ∈ P.C, ∀ j, ‖G y j‖ ≤ B' := fun y hy j =>
    (hG y hy j).trans (hB'def ▸ le_max_left _ _)
  have hdist : ∀ y ∈ P.C, ‖y - P.prox y‖ ≤ 2 * R := fun y hy =>
    (norm_sub_le _ _).trans (by linarith [hR y hy, hR _ (P.mem y)])
  have hρ := P.posρ.le
  let mean : ℕ → H → ℝ := fun n y => ∑ j, p n y j * ⟪y - P.prox y, G y j⟫
  let f : ℕ → J → Ω → ℝ := fun n j ω =>
    2 * P.ρ * a n * (⟪x n ω - P.prox (x n ω), G (x n ω) j⟫ - mean n (x n ω))
  have hf (n j ω) : |f n j ω| ≤ 8 * P.ρ * R * B' * a n := by
    have hx := hmem n ω
    have hv := hdist _ hx
    have hi (j) : |⟪x n ω - P.prox (x n ω), G (x n ω) j⟫| ≤ 2 * R * B' :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul hv (hG' _ hx j) (norm_nonneg _) (by positivity))
    have hm : |mean n (x n ω)| ≤ 2 * R * B' := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc _ ≤ ∑ j, p n (x n ω) j * (2 * R * B') := Finset.sum_le_sum fun j _ => by
              rw [abs_mul, abs_of_nonneg ((hp n _ hx).1 j)]
              exact mul_le_mul_of_nonneg_left (hi j) ((hp n _ hx).1 j)
        _ = 2 * R * B' := by rw [← Finset.sum_mul, (hp n _ hx).2, one_mul]
    have han := ha.nonneg n
    calc |f n j ω| = 2 * P.ρ * a n *
          |⟪x n ω - P.prox (x n ω), G (x n ω) j⟫ - mean n (x n ω)| := by
          simp only [f]; rw [abs_mul, abs_of_nonneg (by positivity)]
      _ ≤ 2 * P.ρ * a n * (2 * R * B' + 2 * R * B') :=
          mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add (hi j) hm)) (by positivity)
      _ = 8 * P.ρ * R * B' * a n := by ring
  have hz (n ω) : ∑ j, p n (x n ω) j * f n j ω = 0 := by
    calc
      _ = 2 * P.ρ * a n * (mean n (x n ω) - (∑ j, p n (x n ω) j) * mean n (x n ω)) := by
        simp only [f, mean]
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intros; ring
      _ = 0 := by rw [(hp n _ (hmem n ω)).2]; ring
  have hcond (n) := sample_centered_predictable ℱ n (hs.observed n) (hs.law n) (f n)
    (C := 8 * P.ρ * R * B' * a n)
    (fun j => hrun.observed_statistic hs.observed n
      (fun y => 2 * P.ρ * a n * (⟪y - P.prox y, G y j⟫ - mean n y))) (hf n) (hz n)
  have hconv := centered_series_limit ℱ (fun n ω => f n (X n ω) ω)
    (fun n => 8 * P.ρ * R * B' * a n) (fun n => (hcond n).1) (fun n => (hcond n).2)
    (fun n ω => hf n _ ω)
    ((ha.square.mul_left ((8 * P.ρ * R * B') ^ 2)).congr fun n => by ring)
  filter_upwards [hconv] with ω hω
  obtain ⟨l, hl⟩ := hω
  have hmean' (n) : mean n (x n ω) = 2 * ⟪x n ω - P.prox (x n ω), P.field (x n ω)⟫ := by
    simp only [mean]
    rw [← real_inner_smul_right, ← hmean n _ (hmem n ω), inner_sum]
    exact Finset.sum_congr rfl fun j _ => (real_inner_smul_right _ _ _).symm
  let E := fun n => P.envelope (x n ω)
  let zz := fun n => 4 * P.ρ * (a n * ‖x n ω - P.prox (x n ω)‖ ^ 2)
  let y := fun n => ∑ i ∈ Finset.range n, f i (X i ω) ω +
    P.ρ * B' ^ 2 * ∑ i ∈ Finset.range n, a i ^ 2
  have hy : Tendsto y atTop (𝓝 (l + P.ρ * B' ^ 2 * ∑' i, a i ^ 2)) :=
    hl.add (ha.square.hasSum.tendsto_sum_nat.const_mul _)
  have hrec : ∀ᶠ n in atTop, E (n+1) + zz n ≤ E n + (y (n+1) - y n) := by
    refine Eventually.of_forall fun n => ?_
    have hstep := P.envelope_step (x n ω) (G (x n ω) (X n ω)) (a n)
    have hsl := P.slope_bound (hmem n ω)
    have hg := hG' _ (hmem n ω) (X n ω)
    have hg2 : ‖G (x n ω) (X n ω)‖ ^ 2 ≤ B' ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg 2
    have han := ha.nonneg n
    have hfe : f n (X n ω) ω = 2 * P.ρ * a n * ⟪x n ω - P.prox (x n ω), G (x n ω) (X n ω)⟫ -
        2 * P.ρ * a n * mean n (x n ω) := by simp only [f]; ring
    have hyd : y (n+1) - y n = f n (X n ω) ω + P.ρ * B' ^ 2 * a n ^ 2 := by
      simp only [y, Finset.sum_range_succ]; ring
    have hE : E (n+1) = P.envelope (P.Γ (x n ω + a n • G (x n ω) (X n ω))) := by
      simp only [E]; rw [hrun.update]
    rw [hE, hyd, hfe]
    simp only [zz, E]
    rw [hmean' n] 
    have h1 : P.ρ * a n ^ 2 * ‖G (x n ω) (X n ω)‖ ^ 2 ≤ P.ρ * B' ^ 2 * a n ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hg2 (mul_nonneg hρ (sq_nonneg (a n)))]
    have h2 : 2 * P.ρ * a n * (2 * ⟪x n ω - P.prox (x n ω), P.field (x n ω)⟫) ≤
        -(4 * P.ρ * (a n * ‖x n ω - P.prox (x n ω)‖ ^ 2)) := by
      nlinarith [mul_le_mul_of_nonneg_left hsl (mul_nonneg hρ han)]
    linarith
  have hzz : ∀ n, 0 ≤ zz n := fun n =>
    mul_nonneg (mul_nonneg (by norm_num) hρ) (mul_nonneg (ha.nonneg n) (sq_nonneg _))
  obtain ⟨-, hsum⟩ := descent_limit (x := E) (z := zz) (y := y)
    (fun n => P.envelope_nonneg (x n ω)) hzz hy hrec
  have hsum' : Summable fun n => a n * ‖x n ω - P.prox (x n ω)‖ ^ 2 := by
    have := hsum.mul_left (1 / (4 * P.ρ))
    refine this.congr fun n => ?_
    have h4 : (4 : ℝ) * P.ρ ≠ 0 := mul_ne_zero (by norm_num) P.posρ.ne'
    simp only [zz]; rw [← mul_assoc, one_div, inv_mul_cancel₀ h4, one_mul]
  refine P.approach ha (fun n => x n ω) (fun n => hmem n ω) hB' (fun n => ?_) hsum'
  rw [hrun.update]
  calc ‖P.Γ (x n ω + a n • G (x n ω) (X n ω)) - x n ω‖
      ≤ ‖x n ω + a n • G (x n ω) (X n ω) - x n ω‖ := P.project_le _ (hmem n ω)
    _ = a n * ‖G (x n ω) (X n ω)‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg (ha.nonneg n)]
    _ ≤ B' * a n := by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hG' _ (hmem n ω) _) (ha.nonneg n)

end ProjectedLoss
end
end Lemmata.RL
