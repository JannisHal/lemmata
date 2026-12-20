module

public import Lemmata.RL.ProjectedPair

@[expose] public section

namespace Lemmata.RL
open MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

/-- The extra tracking charge is summable for every separated power schedule above. -/
theorem power_charge {r : ℝ} (hr : r < 1) : Summable fun n : ℕ =>
    (1/(n+1:ℝ))^2 / (1/(n+1:ℝ)^r) := by
  have h := (summable_nat_add_iff 1).mpr
    (Real.summable_one_div_nat_rpow.mpr (by linarith : 1 < 2-r))
  refine h.congr fun n => ?_
  rw [Nat.cast_add,Nat.cast_one,Real.rpow_sub (by positivity),Real.rpow_two]
  field_simp

namespace Tracking
variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype J]
  {P : ProjectedLoss H} {p : J → ℝ} {fit : H → H} {G Y : H × H → J → H} {B m K : ℝ} {N : ℕ}
  {a b : ℕ → ℝ}

lemma move (h : Bounds P p fit G Y N K) (ha : RobbinsMonro a) (n) (x : H × H)
    (hx : region P N x) (j) : ‖(projectedPairStep P G Y a b n x j).1-x.1‖ ≤ K * a n := by
  apply (P.project_le _ hx.1).trans
  rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg (ha.nonneg _),mul_comm]
  exact mul_le_mul_of_nonneg_right (h.g x hx j) (ha.nonneg n)

private lemma shifted (e y d : H) {m b a K L : ℝ} (hm : 0 < m) (hb : 0 < b)
    (hy : ‖y‖ ≤ K) (hd : ‖d‖ ≤ L*a) :
    ‖e + (b • y + d)‖^2 ≤ ‖e‖^2 + b * (2 * ⟪e,y⟫) + b * (m * ‖e‖^2) +
      (L^2/m * (a^2/b) + 2*K^2*b^2 + 2*L^2*a^2) := by
  have hcross : 2*⟪e,d⟫ ≤ b * (m * ‖e‖^2) + L^2/m * (a^2/b) := by
    have hl := (real_inner_le_norm e d).trans (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
    apply le_trans (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2))
    field_simp; nlinarith only [sq_nonneg (b*m*‖e‖-L*a)]
  have he : ‖b • y + d‖^2 ≤ 2*K^2*b^2 + 2*L^2*a^2 := by
    have hu := norm_add_le (b • y) d
    rw [norm_smul, Real.norm_eq_abs,abs_of_pos hb] at hu
    have hv := hu.trans (add_le_add (mul_le_mul_of_nonneg_left hy hb.le) hd)
    nlinarith only [pow_le_pow_left₀ (norm_nonneg _) hv 2,sq_nonneg (b*K-L*a)]
  rw [norm_add_sq_real e,inner_add_right,real_inner_smul_right]
  linarith only [hcross,he]

def error (fit : H → H) (x : H × H) := x.2 - fit x.1

def charge (B m K : ℝ) (a b : ℕ → ℝ) (n : ℕ) :=
  (B*K)^2/m * (a n^2/b n) + 2*K^2*b n^2 + 2*(B*K)^2*a n^2

lemma fast_step (h : Tracking P p fit G Y B m) (hk : Bounds P p fit G Y N K) (hab : TwoScales a b)
    (n) (x : H × H) (hx : region P N x) (j) :
    ‖error fit (projectedPairStep P G Y a b n x j)‖^2 + b n * (m * ‖error fit x‖^2) ≤
      ‖error fit x‖^2 + b n * (2*⟪error fit x,Y x j⟫ - rowDot p (fun i => 2*⟪error fit x,Y x i⟫)) +
        charge B m K a b n := by
  let z := projectedPairStep P G Y a b n x j
  let d := fit x.1 - fit z.1
  have hd : ‖d‖ ≤ B*K*a n := by
    have hl := h.lip _ hx.1 _ (show z.1 ∈ P.C from (P.nearest _).1)
    rw [norm_sub_rev x.1] at hl
    rw [mul_assoc]; exact hl.trans (mul_le_mul_of_nonneg_left (move (b := b) hk hab.slow n x hx j) h.bound)
  have he : error fit z = error fit x + (b n • Y x j + d) := by
    change x.2 + b n • Y x j - fit z.1 = x.2 - fit x.1 + (b n • Y x j + (fit x.1-fit z.1))
    abel
  rw [show projectedPairStep P G Y a b n x j = z from rfl, he,rowDot_inner]
  have hm : ⟪error fit x,∑ i, p i • Y x i⟫ ≤ -m * ‖error fit x‖^2 := h.fast x hx.1
  unfold charge
  linarith only [shifted (error fit x) _ _ h.coercive (hab.positive n) (hk.y x hx j) hd,
    mul_le_mul_of_nonneg_left hm (hab.fast.nonneg n)]

lemma slow_step (h : Bounds P p fit G Y N K) (ha : RobbinsMonro a) (n) (x : H × H)
    (hx : region P N x) (j) :
    P.envelope (projectedPairStep P G Y a b n x j).1 + a n * (P.ρ * ‖x.1-P.prox x.1‖^2) ≤
      P.envelope x.1 + a n * (2*P.ρ*⟪x.1-P.prox x.1,G x j⟫ -
        rowDot p (fun i => 2*P.ρ*⟪x.1-P.prox x.1,G x i⟫)) +
      P.ρ*K^2 * (a n^2 + a n * ‖error fit x‖^2) := by
  let v := x.1-P.prox x.1
  let g := ∑ i, p i • G x i
  have hb : ⟪v,g-P.field x.1⟫ ≤ ‖v‖ * (K * ‖error fit x‖) :=
    (real_inner_le_norm ..).trans (mul_le_mul_of_nonneg_left (h.bias _ hx) (norm_nonneg _))
  rw [inner_sub_right] at hb
  have hd : 2*⟪v,g⟫ ≤ -‖v‖^2 + K^2 * ‖error fit x‖^2 := by
    have hs : ⟪v,P.field x.1⟫ ≤ -‖v‖^2 := P.slope_bound hx.1
    linarith only [hb,hs,sq_nonneg (‖v‖ - K * ‖error fit x‖)]
  rw [rowDot_inner]
  unfold v g at hd
  simp only [projectedPairStep]
  linarith only [P.envelope_step x.1 (G x j) (a n),
    mul_le_mul_of_nonneg_left hd (mul_nonneg P.posρ.le (ha.nonneg n)),
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (h.g x hx j) 2)
      (mul_nonneg P.posρ.le (sq_nonneg (a n)))]

variable {Ω : Type*} [MeasurableSpace J] [MeasurableSingletonClass J] [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → J}
  {q : ℕ → Ω → H × H}

private lemma local_limit (h : Tracking P p fit G Y B m) (hp : IsProbabilityRow p)
    (hs : RowSampling μ ℱ (fun _ : Unit => p) (fun n ω _ => X n ω)) (hab : TwoScales a b)
    (hc : Summable fun n => a n^2/b n) (hq : SampleRun X q (projectedPairStep P G Y a b))
    (N : ℕ) : ∀ᵐ ω ∂μ, (∀ n, region P N (q n ω)) →
      Tendsto (fun n => error fit (q n ω)) atTop (𝓝 0) ∧
      Summable (fun n => b n * ‖error fit (q n ω)‖^2) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∃ z, P.Stationary z ∧ ‖(q n ω).1-z‖ < ε := by
  obtain ⟨K,hk⟩ := h.bounds N
  have hm := h.coercive
  have hr := P.posρ
  have hf := hq.regional_descent hp hs (region P N) (fun x => ‖error fit x‖^2)
    (fun _ => sq_nonneg _) (fun x j => 2*⟪error fit x,Y x j⟫) (fun x => m*‖error fit x‖^2)
    (fun _ => by positivity) (fun n _ => charge B m K a b n) hab.fast (B := 2*K^2) (by positivity)
    (fun x hx j => by
      rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2),sq]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
        (mul_le_mul (hk.err _ hx) (hk.y _ hx _) (norm_nonneg _) hk.pos)) (by norm_num))
    (fast_step h hk hab)
  have hg := hq.regional_descent hp hs (region P N) (fun x => P.envelope x.1)
    (fun _ => P.envelope_nonneg _) (fun x j => 2*P.ρ*⟪x.1-P.prox x.1,G x j⟫)
    (fun x => P.ρ * ‖x.1-P.prox x.1‖^2) (fun _ => by positivity)
    (fun n x => P.ρ*K^2 * (a n^2 + a n * ‖error fit x‖^2)) hab.slow
    (B := 2*P.ρ*K^2) (by positivity) (fun x hx j => by
      rw [abs_mul,abs_of_pos (by positivity : 0 < 2*P.ρ),sq]
      exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm ..).trans
        (mul_le_mul (hk.gap _ hx) (hk.g _ hx _) (norm_nonneg _) hk.pos)) (by positivity))
    (slow_step hk hab.slow)
  filter_upwards [hf,hg] with ω hw hw'
  intro hx
  obtain ⟨⟨_,ht⟩,hz⟩ := hw hx (((hc.mul_left _).add (hab.fast.square.mul_left _)).add
    (hab.slow.square.mul_left _))
  have hsum : Summable fun n => b n * ‖error fit (q n ω)‖^2 := by
    simpa only [mul_left_comm (b _) m,inv_mul_cancel_left₀ hm.ne'] using hz.mul_left m⁻¹
  have hv := zero_of_clock (fun _ => sq_nonneg _) ht hab.fast hsum
  have hl : Summable fun n => a n * ‖error fit (q n ω)‖^2 := by
    apply hsum.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hab.ratio.eventually_le_const zero_lt_one] with n hn
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hab.slow.nonneg _) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right ((div_le_one (hab.positive n)).mp hn) (sq_nonneg _)
  have ht' := (hw' hx ((hab.slow.square.add hl).mul_left _)).2
  refine ⟨tendsto_zero_iff_norm_tendsto_zero.mpr ?_,hsum,
    P.approach hab.slow (fun n => (q n ω).1) (fun n => (hx n).1) hk.pos ?_ ?_⟩
  · simpa only [Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using hv.sqrt
  · intro n; rw [hq.update]; exact move hk hab.slow n _ (hx n) _
  · simpa only [mul_left_comm (a _) P.ρ,inv_mul_cancel_left₀ hr.ne'] using ht'.mul_left P.ρ⁻¹

/-- Almost-sure tracking and attraction to the projected stationary set. The fast
weights are neither projected nor assumed bounded. This need not select a local minimum. -/
theorem limit (h : Tracking P p fit G Y B m) (hp : IsProbabilityRow p)
    (hs : RowSampling μ ℱ (fun _ : Unit => p) (fun n ω _ => X n ω)) (hab : TwoScales a b)
    (hc : Summable fun n => a n^2/b n) (hq : SampleRun X q (projectedPairStep P G Y a b))
    (hx : ∀ ω, (q 0 ω).1 ∈ P.C) : ∀ᵐ ω ∂μ,
      Tendsto (fun n => (q n ω).2-fit (q n ω).1) atTop (𝓝 0) ∧
      Summable (fun n => b n * ‖(q n ω).2-fit (q n ω).1‖^2) ∧
      ∀ ε > 0, ∀ᶠ n in atTop, ∃ z, P.Stationary z ∧ ‖(q n ω).1-z‖ < ε := by
  have hmem : ∀ n ω, (q n ω).1 ∈ P.C := by
    rintro (_|n) ω
    · exact hx _
    · rw [hq.update]; exact (P.nearest _).1
  filter_upwards [h.bounded hp hs hab.fast hq hmem,ae_all_iff.mpr (h.local_limit hp hs hab hc hq)]
    with ω hω hω'
  obtain ⟨N,hN⟩ := hω
  exact hω' N (fun n => ⟨hmem n ω,hN n⟩)

end Tracking
end
end Lemmata.RL
