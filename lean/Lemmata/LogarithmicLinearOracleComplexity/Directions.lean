module
public import Lemmata.LogarithmicLinearOracleComplexity.Depth

/-! Conversion from direction sets to the volume estimates in a search block. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Module
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {X A S : Set E} {p : Parameters}
  {δ D : ℝ} {z : E}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem sandwich {R : ℝ} (hd : 0 ≤ δ) (hR : 0 < R) (hd' : δ ≤ R)
    (hx : ∀ x ∈ X, ∀ y ∈ X, ‖x-y‖ ≤ R) (ha : ∀ a ∈ A, ‖a-z‖ ≤ R) :
    Metric.closedBall (0:E) R⁻¹ ⊆ directions (body X δ) A z (-1) := by
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right] at hq
  have aux (x : E) (h : ‖x‖ ≤ R) : |⟪q,x⟫| ≤ 1 :=
    (abs_real_inner_le_norm q x).trans ((mul_le_mul hq h (norm_nonneg _) (by positivity)).trans
      (by rw [inv_mul_cancel₀ hR.ne']))
  refine ⟨(width hd).mpr ⟨fun x h y h' => (abs_le.mp (aux _ (hx x h y h'))).2, ?_⟩,
    fun a h => (abs_le.mp (aux _ (ha a h))).1⟩
  exact (mul_le_mul hd' hq (norm_nonneg _) hR.le).trans (by rw [mul_inv_cancel₀ hR.ne'])

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem initialQ (hd : 0 < D) :
    directions (body X D) A z (-1) ⊆ Metric.closedBall (0:E) D⁻¹ := by
  intro q hq
  rw [Metric.mem_closedBall, dist_zero_right, ← one_div, le_div_iff₀ hd, mul_comm]
  exact ((width hd.le).mp hq.1).2

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem testInclusion {u q : E} (hp : u ∈ directions S A z p.threshold)
    (hq : q ∈ directions S A z (-1)) :
    (1-p.α/p.divisor) • u + (p.α/p.divisor) • q ∈ directions S A z (p.α/2) := by
  obtain ⟨ha, ha', _⟩ := p.constants
  by_cases h : p.relaxed = true
  · simp only [Parameters.threshold,Parameters.divisor,h,↓reduceIte] at hp ⊢
    constructor
    · intro v hv
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
      linarith [mul_le_mul_of_nonneg_left (hp.1 v hv) (show 0 ≤ 1-p.α/8 by linarith),
        mul_le_mul_of_nonneg_left (hq.1 v hv) (show 0 ≤ p.α/8 by linarith)]
    · intro a h'
      rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
      nlinarith [mul_le_mul_of_nonneg_left (hp.2 a h') (show 0 ≤ 1-p.α/8 by linarith),
        mul_le_mul_of_nonneg_left (hq.2 a h') (show 0 ≤ p.α/8 by linarith)]
  · simp only [Parameters.threshold,Parameters.divisor,h] at hp ⊢
    exact homothety ha.le ha' hp hq

theorem directionVolume {u : E} (hd : finrank ℝ E = p.d)
    (hp : u ∈ directions S A z p.threshold)
    (hc : IsCompact (directions S A z (p.α/2))) :
    (p.α/p.divisor)^p.d * μ.real (directions S A z (-1)) ≤ μ.real (directions S A z (p.α/2)) := by
  obtain ⟨ha, ha', _⟩ := p.constants
  have hdv := p.divisorPos
  rw [← hd, ← scaleVolume μ _ ((1-p.α/p.divisor) • u) (by positivity : 0 ≤ p.α/p.divisor)]
  apply measureReal_mono _ hc.measure_lt_top.ne
  rintro _ ⟨q,hq,rfl⟩
  exact testInclusion hp hq

theorem growthVolume {U V : Set E} {k : ℝ} (hk : 0 < k) (hc : IsCompact U)
    (h : ∀ q ∈ V, k⁻¹ • q ∈ U) :
    μ.real V ≤ k^finrank ℝ E * μ.real U := by
  rw [← scaleVolume μ U 0 hk.le]
  apply measureReal_mono _ (hc.image (by fun_prop)).measure_lt_top.ne
  intro q hq
  exact ⟨_, h q hq, by simp only [zero_add, smul_inv_smul₀ hk.ne']⟩

/-- All tests before the last fail. The archive is indexed by the number
of additions, so that A n already contains the last response. -/
theorem searchBlock (hd : finrank ℝ E = p.d) (A : ℕ → Set E) (S : Set E) (z : E)
    (n : ℕ) (mono : Monotone A)
    (hq : ∀ i, IsCompact (directions S (A i) z (-1)))
    (hp : ∀ i, IsCompact (directions S (A i) z (p.α/2)))
    (pos : 0 < μ.real (directions S (A n) z (-1)))
    (far : ∀ i < n, (directions S (A i) z p.α).Nonempty)
    (fail : ∀ i, i+1 < n → ∃ (F : E → ℝ) (u : E), Continuous F ∧
      p.β*μ.real (directions S (A i) z (p.α/2)) ≤
        μ.real (directions S (A i) z (p.α/2) ∩ {q | F q ≤ F u}) ∧
      ∀ q ∈ directions S (A (i+1)) z (p.α/2), F u < F q) :
    p.Block (μ.real (directions S (A 0) z (-1))) (μ.real (directions S (A n) z (-1))) n := by
  have sub (m : ℝ) {i j : ℕ} (h : i ≤ j) :
      directions S (A j) z m ⊆ directions S (A i) z m :=
    fun _ hu => ⟨hu.1,fun a ha => hu.2 a (mono h ha)⟩
  refine ⟨pos, measureReal_mono (sub _ (Nat.zero_le n)) (hq 0).measure_lt_top.ne, ?_⟩
  by_cases hn : n = 0
  · exact .inl hn
  obtain ⟨u,h⟩ := far (n-1) (by omega)
  have hu : u ∈ directions S (A (n-1)) z p.threshold :=
    ⟨h.1,fun a ha => p.weaker (h.2 a ha) p.constants.1.le⟩
  have hdv := p.divisorPos
  have hα := p.constants.1
  refine .inr ⟨fun i => μ.real (directions S (A i) z (p.α/2)), ?_, ?_, ?_⟩
  · apply measureReal_mono _ (hq 0).measure_lt_top.ne
    exact fun _ h => ⟨h.1,fun a ha => le_trans (by linarith [p.constants.1]) (h.2 a ha)⟩
  · intro i hi
    obtain ⟨F,u,hF,hdep,hex⟩ := fail i hi
    exact failedCut (hp i) (hp (i+1)) (sub _ (by omega)) hF hdep hex
  · exact (mul_le_mul_of_nonneg_left
      (measureReal_mono (sub _ (Nat.sub_le n 1)) (hq _).measure_lt_top.ne)
      (pow_nonneg (by positivity) _)).trans (directionVolume hd hu (hp _))
end Lemmata.LogarithmicLinearOracleComplexity
