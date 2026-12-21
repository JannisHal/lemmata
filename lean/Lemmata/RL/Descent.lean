module

public import Lemmata.RL.TwoScales
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace Lemmata.RL
open MeasureTheory Filter Function
open scoped Topology
noncomputable section

/-- A summable loss of energy, allowing a perturbation with convergent partial sums.
The perturbation need not be absolutely summable. -/
theorem descent_limit {x z y : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) (hz : ∀ n, 0 ≤ z n)
    {l : ℝ} (hy : Tendsto y atTop (𝓝 l))
    (hs : ∀ᶠ n in atTop, x (n+1) + z n ≤ x n + (y (n+1) - y n)) :
    (∃ r, Tendsto x atTop (𝓝 r)) ∧ Summable z := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  obtain ⟨B,hB⟩ := hy.bddAbove_range
  let u := fun n => x n - y n
  have hu (n) : -B ≤ u n := by unfold u; linarith [hx n, show y n ≤ B from hB ⟨n,rfl⟩]
  have he (n : ℕ) : u (n+1+N) + z (n+N) ≤ u (n+N) := by
    rw [show n+1+N = n+N+1 by omega]; unfold u; linarith only [hN (n+N) (by omega)]
  have hm : Antitone (fun n => u (n+N)) := antitone_nat_of_succ_le fun n =>
    (le_add_of_nonneg_right (hz (n+N))).trans (he n)
  have ht := (tendsto_add_atTop_iff_nat (f := u) N).mp (tendsto_atTop_ciInf hm
    ⟨-B,by rintro _ ⟨n,rfl⟩; exact hu _⟩)
  refine ⟨⟨(⨅ i, u (i+N)) + l, ?_⟩,(summable_nat_add_iff N).mp ?_⟩
  · simpa only [u,sub_add_cancel] using ht.add hy
  · apply summable_of_sum_range_le (fun n => hz (n+N)) (c := u N + B)
    intro n
    have hb : u (n+N) + ∑ i ∈ Finset.range n, z (i+N) ≤ u N := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ]; linarith only [ih,he n]
    linarith only [hb,hu (n+N)]

/-- A nonnegative convergent error with finite accumulated cost on a divergent clock vanishes. -/
theorem zero_of_clock {x a : ℕ → ℝ} {r : ℝ} (hx : ∀ n, 0 ≤ x n) (ht : Tendsto x atTop (𝓝 r))
    (ha : RobbinsMonro a) (hs : Summable fun n => a n * x n) : Tendsto x atTop (𝓝 0) := by
  suffices r = 0 by rwa [← this]
  apply le_antisymm _ (ge_of_tendsto' ht hx)
  by_contra! h
  have hdiv := (not_summable_iff_tendsto_nat_atTop_of_nonneg ha.nonneg).mpr ha.divergent
  apply hdiv
  apply (hs.mul_left (r/2)⁻¹).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [ht.eventually_const_le (half_lt_self h)] with n hn
  rw [Real.norm_eq_abs,abs_of_nonneg (ha.nonneg n),le_inv_mul_iff₀ (half_pos h),mul_comm]
  exact mul_le_mul_of_nonneg_left hn (ha.nonneg n)

/-- A recursion driven by one finite observation per step. No measurable-space instance
or topology on the internal state is needed: all finite-time statistics factor through histories. -/
structure SampleRun {D J Ω : Type*} (X : ℕ → Ω → J) (Q : ℕ → Ω → D)
    (step : ℕ → D → J → D) : Prop where
  initial : ∀ ω ω', Q 0 ω = Q 0 ω'
  update : ∀ n ω, Q (n+1) ω = step n (Q n ω) (X n ω)

namespace SampleRun
variable {D J Ω : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {X : ℕ → Ω → J} {p : J → ℝ} {Q : ℕ → Ω → D} {step : ℕ → D → J → D}

omit [IsProbabilityMeasure μ] in
lemma observed_statistic (h : SampleRun X Q step)
    (ho : ∀ n, Measurable[ℱ (n+1)] (X n)) (n : ℕ) (f : D → ℝ) :
    StronglyMeasurable[ℱ n] (fun ω => f (Q n ω)) := by
  let past := fun n ω (t : Fin n) => X t ω
  have he (m : ℕ) (ω ω') (hp : past m ω = past m ω') : Q m ω = Q m ω' := by
    induction m with
    | zero => exact h.initial ω ω'
    | succ m ih =>
      have hx : X m ω = X m ω' := congrFun hp (Fin.last m)
      rw [h.update,h.update,hx,ih (funext fun t => congrFun hp t.castSucc)]
  have hf : (fun ω => f (Q n ω)).FactorsThrough (past n) := fun _ _ H => congrArg f (he n _ _ H)
  obtain ⟨g,hg⟩ := (factorsThrough_iff _).mp hf
  have hm : Measurable[ℱ n] (past n) := @Measurable.of_eval _ _ _ (ℱ n) _ _ fun t =>
    (ho t).mono (ℱ.mono t.isLt) le_rfl
  rw [hg]
  exact ((measurable_of_finite g).comp hm).stronglyMeasurable

omit [IsProbabilityMeasure μ] in
lemma statistic (h : SampleRun X Q step)
    (hs : RowSampling μ ℱ (fun _ : Unit => p) (fun n ω _ => X n ω)) (n : ℕ) (f : D → ℝ) :
    StronglyMeasurable[ℱ n] (fun ω => f (Q n ω)) :=
  h.observed_statistic (fun t => hs.observed t ()) n f

/-- The centered fluctuations of any finite-history statistic with square-summable envelope. -/
theorem noise (h : SampleRun X Q step) (hp : IsProbabilityRow p)
    (hs : RowSampling μ ℱ (fun _ : Unit => p) (fun n ω _ => X n ω))
    (f : ℕ → D → J → ℝ) {d : ℕ → ℝ} (hd : Summable fun n => d n ^ 2)
    (hb : ∀ n x j, |f n x j| ≤ d n) :
    ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n => ∑ i ∈ Finset.range n,
      (f i (Q i ω) (X i ω) - rowDot p (f i (Q i ω)))) atTop (𝓝 l) := by
  let z := fun n j ω => f n (Q n ω) j - rowDot p (f n (Q n ω))
  have hz (n j ω) : |z n j ω| ≤ 2*d n := by
    have hm : |rowDot p (f n (Q n ω))| ≤ d n := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      calc
        _ ≤ ∑ j, p j * d n := Finset.sum_le_sum fun i _ => by
          rw [abs_mul,abs_of_nonneg (hp.1 i)]; exact mul_le_mul_of_nonneg_left (hb ..) (hp.1 i)
        _ = _ := by rw [← Finset.sum_mul,hp.2,one_mul]
    rw [two_mul]; exact (abs_sub ..).trans (add_le_add (hb ..) hm)
  have hm (n) := hs.sample_centered n () (z n)
    (fun j => h.statistic hs n (fun x => f n x j - rowDot p (f n x))) (hz n) (by
      intro ω; simp only [z, mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp.2,one_mul,rowDot,sub_self])
  apply centered_series_limit ℱ (fun n ω => z n (X n ω) ω) (fun n => 2 * d n)
    (fun n => (hm n).1) (fun n => (hm n).2) (fun n ω => hz n _ ω)
  simpa only [mul_pow] using hd.mul_left (2 ^ 2)

/-- One-sided Lyapunov expansion. The first variation may grow as fast as the energy.
There is no a priori bound on the state, and the step map can change with time. -/
theorem energy (h : SampleRun X Q step) (hp : IsProbabilityRow p)
    (hs : RowSampling μ ℱ (fun _ : Unit => p) (fun n ω _ => X n ω))
    (V : D → ℝ) (hv : ∀ x, 0 ≤ V x) (G : ℕ → D → J → ℝ)
    (loss : ℕ → D → ℝ) (hl : ∀ n x, 0 ≤ loss n x)
    {c d : ℕ → ℝ} (hc : Summable c) (hd : Summable fun n => d n ^ 2)
    (hg : ∀ n x j, |G n x j| ≤ d n * (1 + V x))
    (hm : ∀ᶠ n in atTop, ∀ x, rowDot p (G n x) ≤ -loss n x)
    (he : ∀ᶠ n in atTop, ∀ x j, V (step n x j) ≤ V x + G n x j + c n * (1 + V x)) :
    ∀ᵐ ω ∂μ, (∃ r, Tendsto (fun n => V (Q n ω)) atTop (𝓝 r)) ∧
      Summable (fun n => loss n (Q n ω)) := by
  let f := fun n x j => G n x j / (1 + V x)
  have hpos (x) : 0 < 1 + V x := by linarith [hv x]
  have hb (n x j) : |f n x j| ≤ d n := by
    unfold f; rw [abs_div,abs_of_pos (hpos x)]; exact (div_le_iff₀ (hpos x)).mpr (hg ..)
  filter_upwards [h.noise hp hs f hd hb] with ω hw
  obtain ⟨r,hr⟩ := hw
  let q := fun n => Q n ω
  let u := fun n => 1 + V (q n)
  let z := fun n => loss n (q n) / u n
  let y := fun n => (∑ i ∈ Finset.range n, (f i (q i) (X i ω) - rowDot p (f i (q i)))) +
    ∑ i ∈ Finset.range n, c i
  have hy : Tendsto y atTop (𝓝 (r + ∑' i, c i)) := hr.add hc.hasSum.tendsto_sum_nat
  have hz (n) : 0 ≤ z n := div_nonneg (hl ..) (hpos _).le
  have ha (n) : 0 ≤ Real.log (u n) := Real.log_nonneg (le_add_of_nonneg_right (hv _))
  have hstep : ∀ᶠ n in atTop, Real.log (u (n+1)) + z n ≤ Real.log (u n) + (y (n+1) - y n) := by
    filter_upwards [hm,he] with n hn hen
    have hm' : rowDot p (f n (q n)) = rowDot p (G n (q n)) / u n := by
      simp only [f,rowDot,u,← mul_div_assoc,Finset.sum_div]
    have he' : u (n+1) ≤ u n + G n (q n) (X n ω) + c n * u n := by
      unfold u q; rw [h.update]; linarith only [hen (Q n ω) (X n ω)]
    have hu : 0 < u n := hpos _
    have hu' : 0 < u (n+1) := hpos _
    have hlog := Real.log_le_sub_one_of_pos (div_pos hu' hu)
    rw [Real.log_div hu'.ne' hu.ne'] at hlog
    have hsum : y (n+1) - y n = f n (q n) (X n ω) - rowDot p (G n (q n)) / u n + c n := by
      unfold y; rw [Finset.sum_range_succ, Finset.sum_range_succ, hm']; ring
    rw [hsum]
    have hg' : u (n+1) / u n - 1 + z n ≤ f n (q n) (X n ω) - rowDot p (G n (q n)) / u n + c n := by
      change _ - 1 + loss n (q n) / u n ≤ G n (q n) (X n ω) / u n - _ + _
      field_simp; linarith only [he',hn (q n)]
    linarith only [hlog,hg']
  obtain ⟨⟨l,ht⟩,hsum⟩ := descent_limit ha hz hy hstep
  have ht' : Tendsto u atTop (𝓝 (Real.exp l)) := ht.rexp.congr fun n => Real.exp_log (hpos _)
  obtain ⟨B,hB⟩ := ht'.bddAbove_range
  refine ⟨⟨Real.exp l - 1, ?_⟩, Summable.of_nonneg_of_le (fun _ => hl ..) ?_ (hsum.mul_left B)⟩
  · simpa [u,q] using ht'.sub_const 1
  · intro n
    have hf := mul_le_mul_of_nonneg_right (show u n ≤ B from hB ⟨n,rfl⟩) (hz n)
    rwa [show u n * z n = loss n (Q n ω) by unfold z; rw [mul_div_cancel₀ _ (hpos _).ne']] at hf

end SampleRun
end
end Lemmata.RL
