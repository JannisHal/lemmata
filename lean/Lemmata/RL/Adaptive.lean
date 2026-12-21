module

public import Lemmata.RL.Descent
public import Lemmata.RL.AsyncPath

@[expose] public section

namespace Lemmata.RL.SampleRun
open MeasureTheory Filter Function
open scoped Topology
noncomputable section

variable {D J Ω I : Type*} [Fintype I] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {X : ℕ → Ω → J} {q : ℕ → Ω → D} {step : ℕ → D → J → D}

/-- The conditional law of the finite observation may depend on the state before
the update. This state can contain arbitrary deterministic memory of past draws. -/
structure AdaptiveLaw (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (p : ℕ → D → J → ℝ)
    (q : ℕ → Ω → D) (X : ℕ → Ω → J) : Prop where
  observed : ∀ n, Measurable[ℱ (n+1)] (X n)
  law : ∀ n j, μ[Set.indicator {ω | X n ω = j} (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[μ]
    fun ω => p n (q n ω) j

variable {p : ℕ → D → J → ℝ}

def record (u : D → I → ℝ) (v : I → ℝ) (q : ℕ → Ω → D) : ℕ → Ω → ℝ
  | 0, ω => max (1+‖v‖) ‖u (q 0 ω)-v‖
  | n+1, ω => max (record u v q n ω) ‖u (q (n+1) ω)-v‖

omit [MeasurableSpace J] [MeasurableSingletonClass J] mΩ in
lemma record_bounds (u : D → I → ℝ) (v : I → ℝ) (q : ℕ → Ω → D) (n) (ω) :
    1+‖v‖ ≤ record u v q n ω ∧ ‖u (q n ω)-v‖ ≤ record u v q n ω := by
  induction n with
  | zero => exact ⟨le_max_left ..,le_max_right ..⟩
  | succ n ih => exact ⟨ih.1.trans (le_max_left ..),le_max_right ..⟩

/-- A common contraction estimate for adaptive sampled updates. `d` is the effective mass
in each coordinate; it can vanish. The noise bound does not divide by that mass. -/
theorem adaptive_limit (h : SampleRun X q step) (hs : AdaptiveLaw μ ℱ p q X)
    (hp : ∀ n x, IsProbabilityRow (p n x)) (u : D → I → ℝ) (v : I → ℝ)
    (g : ℕ → D → I → J → ℝ) (d : ℕ → D → I → ℝ) {a : ℕ → ℝ} (ha : RobbinsMonro a)
    {k L B : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1) (hL : 0 ≤ L)
    (hd : ∀ n x i, 0 ≤ d n x i ∧ d n x i ≤ B)
    (hg : ∀ n x i j, |g n x i j| ≤ L*(1+‖u x‖))
    (hm : ∀ n x i, |d n x i * (u x-v) i + rowDot (p n x) (g n x i)| ≤ d n x i * (k*‖u x-v‖))
    (he : ∀ n x i j, u (step n x j) i = u x i + a n * g n x i j)
    (hv : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, a t * d t (q t ω) i) atTop atTop) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => u (q n ω)) atTop (𝓝 v) := by
  let b := record u v q
  have hb (n ω) : 0 < b n ω := (by positivity : 0 < 1+‖v‖).trans_le (record_bounds u v q n ω).1
  let next := fun n (x : D × ℝ) j => (step n x.1 j,max x.2 ‖u (step n x.1 j)-v‖)
  have hq : SampleRun X (fun n ω => (q n ω,b n ω)) next := by
    constructor
    · intro ω ω'; simp only [b,record,h.initial ω ω']
    · intro n ω; simp only [b,record,h.update,next]
  let mean := fun n x i => rowDot (p n x) (g n x i)
  let f := fun n i j ω => a n / b n ω * (g n (q n ω) i j - mean n (q n ω) i)
  let z := fun n i ω => f n i (X n ω) ω
  have hf (n i j ω) : |f n i j ω| ≤ 4*L*a n := by
    have ht := record_bounds u v q n ω
    have hu : 1+‖u (q n ω)‖ ≤ 2*b n ω := by
      unfold b; linarith only [ht.1,ht.2,norm_le_norm_sub_add (u (q n ω)) v]
    have hb' (j) := (hg n (q n ω) i j).trans (mul_le_mul_of_nonneg_left hu hL)
    have ha' : |mean n (q n ω) i| ≤ L*(2*b n ω) := by
      apply (Finset.abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ j, p n (q n ω) j * (L*(2*b n ω)) := Finset.sum_le_sum fun l _ => by
          rw [abs_mul,abs_of_nonneg ((hp _ _).1 l)]; exact mul_le_mul_of_nonneg_left (hb' _) ((hp _ _).1 _)
        _ = _ := by rw [← Finset.sum_mul,(hp _ _).2,one_mul]
    unfold f
    rw [abs_mul,abs_of_nonneg (div_nonneg (ha.nonneg _) (hb _ _).le)]
    apply le_trans (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add (hb' j) ha'))
      (div_nonneg (ha.nonneg _) (hb _ _).le))
    have := hb n ω
    rw [div_mul_eq_mul_div,div_le_iff₀ this]; exact le_of_eq (by ring)
  have hcond (n i) : StronglyMeasurable[ℱ (n+1)] (z n i) ∧ μ[z n i | ℱ n] =ᵐ[μ] 0 := by
    apply sample_centered_predictable ℱ n (p := fun ω => p n (q n ω)) (hs.observed n) (hs.law n)
      (f n i) _ (hf n i)
    · intro ω
      calc
        _ = a n / b n ω * (mean n (q n ω) i - (∑ j, p n (q n ω) j) * mean n (q n ω) i) := by
          unfold f mean rowDot
          rw [Finset.sum_mul,← Finset.sum_sub_distrib,Finset.mul_sum]
          apply Finset.sum_congr rfl; intros; ring
        _ = 0 := by rw [(hp _ _).2]; ring
    · intro j
      exact hq.observed_statistic hs.observed n (fun x => a n / x.2 * (g n x.1 i j - mean n x.1 i))
  have hconv : ∀ᵐ ω ∂μ, ∀ i, ∃ l, Tendsto (fun n => ∑ t ∈ Finset.range n, z t i ω) atTop (𝓝 l) := by
    apply ae_all_iff.mpr
    intro i
    apply centered_series_limit ℱ (fun n => z n i) (fun n => 4*L*a n) (fun n => (hcond n i).1)
      (fun n => (hcond n i).2) (fun n ω => hf n i (X n ω) ω)
    simpa only [mul_pow (4*L)] using ha.square.mul_left ((4*L)^2)
  filter_upwards [hconv,hv] with ω hw hvisit
  choose l hl using hw
  let m := fun n i => ∑ t ∈ Finset.range n, z t i ω
  have ht : Tendsto m atTop (𝓝 l) := tendsto_pi_nhds.mpr hl
  let e := fun n => u (q n ω)-v
  let c := fun n i => a n * d n (q n ω) i
  let w := fun n i => (d n (q n ω) i * e n i + mean n (q n ω) i) / d n (q n ω) i
  have hc (n i) : 0 ≤ c n i := mul_nonneg (ha.nonneg _) (hd ..).1
  have hw' (n i) : d n (q n ω) i * w n i = d n (q n ω) i * e n i + mean n (q n ω) i ∧
      |w n i| ≤ k*‖e n‖ := by
    have hh : |d n (q n ω) i * e n i + mean n (q n ω) i| ≤ d n (q n ω) i * (k*‖e n‖) := hm ..
    rcases (hd n (q n ω) i).1.eq_or_lt with h₀|h₀
    · simp only [w,← h₀,zero_mul,zero_add,div_zero,abs_zero] at hh ⊢
      exact ⟨(abs_nonpos_iff.mp hh).symm,mul_nonneg hk (norm_nonneg _)⟩
    · unfold w; rw [mul_div_cancel₀ _ h₀.ne',abs_div,abs_of_pos h₀,div_le_iff₀ h₀,mul_comm (k * ‖e n‖)]
      exact ⟨rfl,hh⟩
  have hnorm (n) : ‖w n‖ ≤ k * ‖e n‖ := (pi_norm_le_iff_of_nonneg
    (mul_nonneg hk (norm_nonneg _))).mpr fun i => (hw' n i).2
  have hstep (n i) : e (n+1) i = (1-c n i)*e n i + c n i*w n i + b n ω*(m (n+1) i-m n i) := by
    simp only [c,m,Finset.sum_range_succ,add_sub_cancel_left,z,f]
    rw [mul_assoc (a n), (hw' n i).1]
    unfold e; rw [h.update,Pi.sub_apply,he,Pi.sub_apply]
    have := hb n ω; field_simp; ring
  have hsml : ∀ᶠ n in atTop, ∀ i, c n i ≤ 1 := by
    have ha' : Tendsto a atTop (𝓝 0) := by
      simpa only [Real.sqrt_sq (ha.nonneg _),Real.sqrt_zero] using ha.square.tendsto_atTop_zero.sqrt
    have hl' : Tendsto (fun n => a n * B) atTop (𝓝 0) := by simpa using ha'.mul_const B
    filter_upwards [hl'.eventually_le_const zero_lt_one] with n hn
    exact fun i => (mul_le_mul_of_nonneg_left (hd _ _ _).2 (ha.nonneg _)).trans hn
  obtain ⟨N,hN⟩ := eventually_atTop.1 hsml
  have hv' (i) : Tendsto (fun n => ∑ t ∈ Finset.range n, c (t+N) i) atTop atTop := by
    apply tendsto_atTop.2
    intro R
    have ht' : Tendsto (fun n => ∑ t ∈ Finset.range n, c t i) atTop atTop := hvisit i
    filter_upwards [((tendsto_add_atTop_iff_nat N).mpr ht').eventually
      (eventually_ge_atTop (R + ∑ t ∈ Finset.range N, c t i))] with n hn
    rw [Nat.add_comm n N,Finset.sum_range_add] at hn
    simpa only [Nat.add_comm N] using
      (show R ≤ ∑ t ∈ Finset.range n, c (N+t) i by linarith only [hn])
  have hh := async_noise_limit hk hk₁ (fun n => c (n+N)) (fun _ _ => hc _ _)
    (fun n => hN _ (Nat.le_add_left N n)) hv' (fun n => e (n+N)) (fun n => w (n+N))
    (fun n => m (n+N)) (fun n => b (n+N) ω) (fun n => hb _ ω) (record_bounds u v q _ ω).2
    (fun n => by rw [Nat.add_right_comm n 1]; rfl) (fun n => hnorm _)
    ((tendsto_add_atTop_iff_nat N).mpr ht) (fun n i => by rw [Nat.add_right_comm n 1]; exact hstep _ i)
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa only [e,sub_add_cancel,zero_add] using hh.add_const v

end
end Lemmata.RL.SampleRun
