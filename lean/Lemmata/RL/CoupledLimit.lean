module

public import Lemmata.RL.Descent
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

namespace Lemmata.RL
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {H J Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype J]

/-- Coupled error coordinates: the slow error and the error about the *current* fast fit. -/
def pairEnergy (x : H × H) : ℝ := ‖x.1‖^2 + ‖x.2‖^2

omit [InnerProductSpace ℝ H] in
lemma pairEnergy_nonneg (x : H × H) : 0 ≤ pairEnergy x := by unfold pairEnergy; positivity

/-- Movement of the fast fit contributes `a • R`, in addition to the actual fast update. -/
def coupledStep (G R Y : H × H → J → H) (a b : ℕ → ℝ) (n : ℕ) (x : H × H) (j : J) : H × H :=
  (x.1 + a n • G x j, x.2 + (a n • R x j + b n • Y x j))

private lemma pair_expansion (x : H × H) (g r y : H) (a b : ℝ) :
    pairEnergy (x.1 + a • g, x.2 + (a • r + b • y)) ≤
      pairEnergy x + (2*a * (⟪x.1,g⟫ + ⟪x.2,r⟫) + 2*b * ⟪x.2,y⟫) +
      2 * (a^2 + b^2) * (‖g‖^2 + ‖r‖^2 + ‖y‖^2) := by
  have hx : ‖a • r + b • y‖^2 ≤ 2*‖a • r‖^2 + 2*‖b • y‖^2 := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le ..) 2).trans
    nlinarith only [sq_nonneg (‖a • r‖ - ‖b • y‖)]
  simp only [pairEnergy, norm_add_sq_real x.1, norm_add_sq_real x.2, inner_add_right,
    real_inner_smul_right, norm_smul,mul_pow,Real.norm_eq_abs,sq_abs] at hx ⊢
  linarith only [hx,sq_nonneg (a*‖g‖),sq_nonneg (b*‖g‖),sq_nonneg (b*‖r‖),sq_nonneg (a*‖y‖)]

private lemma pair_first_bound (x : H × H) (g r y : H) {a b C : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg : ‖g‖^2 + ‖r‖^2 + ‖y‖^2 ≤ C * (1 + pairEnergy x)) :
    |2*a * (⟪x.1,g⟫ + ⟪x.2,r⟫) + 2*b * ⟪x.2,y⟫| ≤
      (1+C) * (a+b) * (1 + pairEnergy x) := by
  have h (u v : H) : 2*|⟪u,v⟫| ≤ ‖u‖^2 + ‖v‖^2 := by
    nlinarith only [sq_nonneg (‖u‖-‖v‖),abs_real_inner_le_norm u v]
  rw [mul_assoc (1+C),mul_left_comm]
  apply (abs_add_le ..).trans
  rw [abs_mul (2*a),abs_mul (2*b),abs_of_nonneg (by positivity : 0 ≤ 2*a),
    abs_of_nonneg (by positivity : 0 ≤ 2*b),add_mul]
  apply add_le_add
  · rw [mul_comm 2 a,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ ha
    unfold pairEnergy at *
    linarith only [hg,h x.1 g,h x.2 r,abs_add_le ⟪x.1,g⟫ ⟪x.2,r⟫,sq_nonneg ‖y‖]
  · rw [mul_comm 2 b,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hb
    unfold pairEnergy at *
    linarith only [hg,h x.2 y,sq_nonneg ‖x.1‖,sq_nonneg ‖g‖,sq_nonneg ‖r‖]

lemma RobbinsMonro.add_square {a b : ℕ → ℝ} (ha : RobbinsMonro a) (hb : RobbinsMonro b) :
    Summable fun n => (a n + b n)^2 := by
  apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ ((ha.square.add hb.square).mul_left 2)
  intro n; nlinarith [sq_nonneg (a n - b n)]

variable [MeasurableSpace J] [MeasurableSingletonClass J] [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {p : J → ℝ}
  {X : ℕ → Ω → J} {a b : ℕ → ℝ}

/-- Joint convergence for two clocks. The slow drift is allowed to be expansive in the
tracking error; separation of the clocks absorbs that cost. The two samples can coincide. -/
theorem coupled_limit (hp : IsProbabilityRow p)
    (hs : RowSampling μ ℱ (fun _ : Unit => p) (fun n ω _ => X n ω)) (hab : TwoScales a b)
    (G R Y : H × H → J → H) {C m : ℝ} (hC : 0 ≤ C) (hm : 0 < m)
    (hg : ∀ x j, ‖G x j‖^2 + ‖R x j‖^2 + ‖Y x j‖^2 ≤ C * (1 + pairEnergy x))
    (hslo : ∀ x, ⟪x.1, ∑ j, p j • G x j⟫ + ⟪x.2, ∑ j, p j • R x j⟫ ≤
      -m * ‖x.1‖^2 + C * ‖x.2‖^2)
    (hfst : ∀ x, ⟪x.2, ∑ j, p j • Y x j⟫ ≤ -m * ‖x.2‖^2)
    (q : ℕ → Ω → H × H) (hr : SampleRun X q (coupledStep G R Y a b)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (q n ω).1) atTop (𝓝 0) ∧
      Tendsto (fun n => (q n ω).2) atTop (𝓝 0) := by
  let g := fun n (x : H × H) j =>
    2*a n * (⟪x.1,G x j⟫ + ⟪x.2,R x j⟫) + 2*b n * ⟪x.2,Y x j⟫
  let c := fun n => (2*C) * (a n^2 + b n^2)
  let d := fun n => (1+C) * (a n + b n)
  let loss := fun n (x : H × H) => m * (a n * pairEnergy x)
  have ha := hab.slow.nonneg
  have hb := hab.fast.nonneg
  have hc : Summable c := (hab.slow.square.add hab.fast.square).mul_left _
  have hd : Summable (fun n => d n ^ 2) := by
    simpa only [d,mul_pow] using (hab.slow.add_square hab.fast).mul_left ((1+C)^2)
  have hmean : ∀ᶠ n in atTop, ∀ x, rowDot p (g n x) ≤ - loss n x := by
    filter_upwards [hab.ratio.eventually_le_const (by positivity : 0 < m / (C+m))] with n hn
    have hcmp : a n * (C+m) ≤ m * b n := by
      rwa [div_le_div_iff₀ (hab.positive n) (by positivity)] at hn
    intro x
    have he : rowDot p (g n x) =
        2*a n * (⟪x.1, ∑ j, p j • G x j⟫ + ⟪x.2, ∑ j, p j • R x j⟫) +
        2*b n * ⟪x.2, ∑ j, p j • Y x j⟫ := by
      simp only [g,rowDot,inner_sum,real_inner_smul_right,← Finset.sum_add_distrib,Finset.mul_sum]
      apply Finset.sum_congr rfl; intros; ring
    rw [he]; unfold loss pairEnergy
    linarith only [mul_le_mul_of_nonneg_left (hslo x) (ha n),mul_le_mul_of_nonneg_left (hfst x) (hb n),
      mul_le_mul_of_nonneg_right hcmp (sq_nonneg ‖x.2‖),mul_nonneg (mul_nonneg hm.le (ha n))
        (add_nonneg (sq_nonneg ‖x.1‖) (sq_nonneg ‖x.2‖))]
  have he (n x j) : pairEnergy (coupledStep G R Y a b n x j) ≤
      pairEnergy x + g n x j + c n * (1 + pairEnergy x) := by
    apply (pair_expansion x (G x j) (R x j) (Y x j) (a n) (b n)).trans
    apply add_le_add le_rfl
    unfold c
    linarith only [mul_le_mul_of_nonneg_left (hg x j) (by positivity : 0 ≤ a n^2 + b n^2)]
  filter_upwards [hr.energy hp hs pairEnergy pairEnergy_nonneg g loss
    (fun n x => mul_nonneg hm.le (mul_nonneg (ha n) (pairEnergy_nonneg _))) hc hd
    (fun n x j => pair_first_bound _ _ _ _ (ha n) (hb n) (hg x j)) hmean (Eventually.of_forall he)] with ω hw
  obtain ⟨⟨r,ht⟩,hz⟩ := hw
  have hsum : Summable (fun n => a n * pairEnergy (q n ω)) := by
    simpa only [loss, inv_mul_cancel_left₀ hm.ne'] using hz.mul_left m⁻¹
  have hv := zero_of_clock (fun n => pairEnergy_nonneg (q n ω)) ht hab.slow hsum
  have hl (f : H × H → H) (hf : ∀ x, ‖f x‖^2 ≤ pairEnergy x) :
      Tendsto (fun n => f (q n ω)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hs' := squeeze_zero (fun n => sq_nonneg ‖f (q n ω)‖) (fun n => hf (q n ω)) hv
    simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hs'.sqrt
  exact ⟨hl Prod.fst (fun x => le_add_of_nonneg_right (sq_nonneg _)),
    hl Prod.snd (fun x => le_add_of_nonneg_left (sq_nonneg _))⟩

end
end Lemmata.RL
