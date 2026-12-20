module

public import Lemmata.RLModelMismatch.Proof.AsyncPath
public import Lemmata.RLModelMismatch.Proof.FiniteSampling

@[expose] public section

namespace Lemmata.RLModelMismatch
open MeasureTheory Filter Function
open scoped Topology
noncomputable section

variable {I J Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable [MeasurableSpace I] [MeasurableSingletonClass I]
  {ℱ : Filtration ℕ mΩ} {V : ℕ → Ω → I} {X : ℕ → Ω → J}

/-- Only the visited coordinate needs a sample. Its identity is known before
the observation and can depend on the entire history. -/
structure VisitSampling (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (p : I → J → ℝ)
    (V : ℕ → Ω → I) (X : ℕ → Ω → J) : Prop where
  selected : ∀ n, Measurable[ℱ n] (V n)
  observed : ∀ n, Measurable[ℱ (n+1)] (X n)
  law : ∀ n j, μ[Set.indicator {ω | X n ω = j} (fun _ => (1 : ℝ)) | ℱ n] =ᵐ[μ]
    fun ω => p (V n ω) j

open scoped Classical

/-- Number of times the row has been selected strictly before step `n`. -/
def visits (V : ℕ → Ω → I) : ℕ → Ω → I → ℕ
  | 0, _, _ => 0
  | n+1, ω, i => if V n ω = i then visits V n ω i + 1 else visits V n ω i

def visitStep (V : ℕ → Ω → I) (a : I → ℕ → ℝ) (n : ℕ) (ω : Ω) (i : I) :=
  if V n ω = i then a i (visits V n ω i) else 0

omit [MeasurableSpace I] [MeasurableSingletonClass I] [Fintype I] mΩ in
/-- Changing clocks preserves both step sums and sums of squares exactly. -/
theorem visit_sum (V : ℕ → Ω → I) (a : I → ℕ → ℝ) (f : ℝ → ℝ) (hf : f 0 = 0)
    (ω : Ω) (i : I) (n : ℕ) :
    ∑ t ∈ Finset.range n, f (visitStep V a t ω i) = ∑ t ∈ Finset.range (visits V n ω i), f (a i t) := by
  induction n with
  | zero => simp [visits]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases h : V n ω = i <;> simp [visits, visitStep, h, Finset.sum_range_succ, hf]

namespace FiniteOracle
variable (O : FiniteOracle I J) (a : I → ℕ → ℝ) (q₀ : I → ℝ) (V : ℕ → Ω → I) (X : ℕ → Ω → J)

/-- The selected row alone is updated, using its local step index. -/
def visitRun : ℕ → Ω → I → ℝ
  | 0, _ => q₀
  | n+1, ω =>
    let q := visitRun n ω
    fun i => (1 - visitStep V a n ω i) * q i + visitStep V a n ω i * O.target q i (X n ω)

def visitScale (v : I → ℝ) : ℕ → Ω → ℝ
  | 0, _ => max (1 + ‖v‖) ‖q₀-v‖
  | n+1, ω => max (visitScale v n ω) ‖O.visitRun a q₀ V X (n+1) ω - v‖

omit [MeasurableSpace I] [MeasurableSingletonClass I] [MeasurableSpace J] [MeasurableSingletonClass J] mΩ in
lemma visit_bounds (v : I → ℝ) (n : ℕ) (ω : Ω) :
    1 + ‖v‖ ≤ O.visitScale a q₀ V X v n ω ∧ ‖O.visitRun a q₀ V X n ω - v‖ ≤ O.visitScale a q₀ V X v n ω := by
  induction n with
  | zero => exact ⟨le_max_left .., le_max_right ..⟩
  | succ n ih => rw [visitScale]; exact ⟨ih.1.trans (le_max_left ..), le_max_right ..⟩

variable {V X}

omit [IsProbabilityMeasure μ] in
/-- The chosen index is available at the current time, but the observation
history used by the iterate contains only earlier times. -/
lemma visit_statistic (hX : VisitSampling μ ℱ O.p V X) (v : I → ℝ) (n : ℕ)
    (f : I → (I → ℕ) → (I → ℝ) → ℝ → ℝ) :
    StronglyMeasurable[ℱ n] (fun ω => f (V n ω) (visits V n ω) (O.visitRun a q₀ V X n ω)
      (O.visitScale a q₀ V X v n ω)) := by
  let past := fun n ω (t : Fin n) => (V t ω,X t ω)
  let q := O.visitRun a q₀ V X
  let b := O.visitScale a q₀ V X v
  have he (m : ℕ) (ω ω') (h : past m ω = past m ω') :
      visits V m ω = visits V m ω' ∧ q m ω = q m ω' ∧ b m ω = b m ω' := by
    induction m with
    | zero => exact ⟨rfl,rfl,rfl⟩
    | succ m ih =>
      have hp : past m ω = past m ω' := funext fun t => congrFun h t.castSucc
      obtain ⟨hc,hq,hb⟩ := ih hp
      have hv : V m ω = V m ω' := congrArg Prod.fst (congrFun h (Fin.last m))
      have hx : X m ω = X m ω' := congrArg Prod.snd (congrFun h (Fin.last m))
      have hq' : q (m+1) ω = q (m+1) ω' := by
        unfold q at *
        simp only [visitRun, visitStep, hv, hx, hc, hq]
      refine ⟨?_, hq', ?_⟩
      · funext i; simp only [visits, hv, hc]
      · unfold b q at *; rw [visitScale, visitScale, hb, hq']
  have hmeas : Measurable[ℱ n] (past n) := by
    refine @Measurable.of_eval _ _ _ (ℱ n) _ _ fun t => ?_
    exact ((hX.selected t).mono (ℱ.mono t.isLt.le) le_rfl).prodMk
      ((hX.observed t).mono (ℱ.mono t.isLt) le_rfl)
  let g := fun ω => f (V n ω) (visits V n ω) (q n ω) (b n ω)
  let h := fun ω => (V n ω,past n ω)
  have hf : g.FactorsThrough h := by
    intro ω ω' hw
    obtain ⟨hv,hp⟩ := Prod.mk.inj hw
    obtain ⟨hc,hq,hb⟩ := he n ω ω' hp
    unfold g; rw [hv,hc,hq,hb]
  obtain ⟨G,hG⟩ := (factorsThrough_iff _).mp hf
  change StronglyMeasurable[ℱ n] g
  rw [hG]
  exact ((measurable_of_finite G).comp ((hX.selected n).prodMk hmeas)).stronglyMeasurable

/-- One-coordinate stochastic approximation under arbitrary predictable
visitation. Each coordinate has a local Robbins–Monro clock; infinite visitation
is required almost surely but no frequency or mixing bound is needed. -/
theorem ae_visit_limit (hX : VisitSampling μ ℱ O.p V X) (ha : ∀ i, RobbinsMonro (a i))
    (hvis : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => visits V n ω i) atTop atTop)
    (v : I → ℝ) {k : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1)
    (hl : ∀ q, ‖O.mean q - v‖ ≤ k * ‖q - v‖) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => O.visitRun a q₀ V X n ω) atTop (𝓝 v) := by
  obtain ⟨L,hL,hg⟩ := O.growth
  let q := O.visitRun a q₀ V X
  let b := O.visitScale a q₀ V X v
  let d := visitStep V a
  have hd (n ω i) : 0 ≤ d n ω i := by
    unfold d visitStep; split; exact (ha _).nonneg _; exact le_rfl
  have hb (n ω) : 0 < b n ω := (by positivity : 0 < 1 + ‖v‖).trans_le
    (O.visit_bounds a q₀ V X v n ω).1
  let f := fun (n : ℕ) (i : I) (j : J) (ω : Ω) => d n ω i / b n ω *
    (O.target (q n ω) i j - O.mean (q n ω) i)
  let z := fun n i ω => f n i (X n ω) ω
  have hbound (n i j ω) : |f n i j ω| ≤ 2 * L * d n ω i := by
    have hs := O.visit_bounds a q₀ V X v n ω
    have hq : 1 + ‖q n ω‖ ≤ 2 * b n ω := by
      have he : ‖q n ω‖ ≤ ‖q n ω - v‖ + ‖v‖ := by simpa using norm_add_le (q n ω - v) v
      unfold b q at *
      linarith only [hs.1, hs.2, he]
    unfold f
    rw [abs_mul, abs_of_nonneg (div_nonneg (hd n ω i) (hb n ω).le)]
    apply le_trans (mul_le_mul_of_nonneg_left ((hg (q n ω) i j).trans
      (mul_le_mul_of_nonneg_left hq hL)) (div_nonneg (hd n ω i) (hb n ω).le))
    have hp := hb n ω
    exact le_of_eq (by field_simp)
  -- Charge the square of a disturbance to the visit index, not global time.
  have hsquare (n ω i) : ∑ t ∈ Finset.range n, (2 * L * d t ω i) ^ 2 ≤
      (2 * L)^2 * ∑' t, a i t ^ 2 := by
    simp only [mul_pow, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show ∑ t ∈ Finset.range n, d t ω i ^ 2 = _ from visit_sum V a (fun x => x^2) (by norm_num) ω i n]
    exact (ha i).square.sum_le_tsum _ (fun _ _ => sq_nonneg _)
  have hcond (n i) : StronglyMeasurable[ℱ (n+1)] (z n i) ∧ μ[z n i | ℱ n] =ᵐ[μ] 0 := by
    have hC (j ω) : |f n i j ω| ≤ Real.sqrt ((2 * L)^2 * ∑' t, a i t ^ 2) := by
      apply (hbound n i j ω).trans
      rw [← sq_le_sq₀ (mul_nonneg (by positivity) (hd n ω i)) (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity)]
      exact le_trans (Finset.single_le_sum (f := fun t => (2 * L * d t ω i)^2) (fun _ _ => sq_nonneg _)
        (Finset.self_mem_range_succ n)) (hsquare (n+1) ω i)
    apply sample_centered_predictable ℱ n (p := fun ω => O.p (V n ω)) (hX.observed n) (hX.law n)
      (f n i) _ hC
    · intro ω
      by_cases h : V n ω = i
      · rw [h]
        calc
          _ = d n ω i / b n ω * ((∑ j, O.p i j * O.target (q n ω) i j) -
              (∑ j, O.p i j) * O.mean (q n ω) i) := by
            rw [Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j _
            unfold f; ring
          _ = 0 := by rw [O.mean_eq, (O.prob i).2]; ring
      · simp [f,d,visitStep,h]
    · intro j
      exact O.visit_statistic a q₀ hX v n (fun r c x B =>
        (if r = i then a i (c i) else 0) / B * (O.target x i j - O.mean x i))
  have hconv : ∀ᵐ ω ∂μ, ∀ i, ∃ l, Tendsto (fun n => ∑ j ∈ Finset.range n, z j i ω) atTop (𝓝 l) := by
    apply ae_all_iff.mpr
    intro i
    apply centered_square_limit ℱ (fun n => z n i) (fun n => (hcond n i).1) (fun n => (hcond n i).2)
      (C := (2 * L)^2 * ∑' t, a i t ^ 2) (by positivity)
    intro n ω
    apply le_trans _ (hsquare n ω i)
    exact Finset.sum_le_sum fun t _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hbound t i (X t ω) ω) 2
  filter_upwards [hconv,hvis] with ω hω hv
  choose l hl' using hω
  let m := fun n i => ∑ j ∈ Finset.range n, z j i ω
  have hm : Tendsto m atTop (𝓝 l) := tendsto_pi_nhds.mpr hl'
  have hstep (n i) : (q (n+1) ω - v) i = (1 - d n ω i) * (q n ω - v) i +
      d n ω i * (O.mean (q n ω) - v) i + b n ω * (m (n+1) i - m n i) := by
    simp only [Pi.sub_apply, m, Finset.sum_range_succ, add_sub_cancel_left, z, f]
    rw [show q (n+1) ω i = (1 - d n ω i) * q n ω i + d n ω i * O.target (q n ω) i (X n ω) by rfl]
    have hp := hb n ω
    field_simp; ring
  -- Discard a single path-dependent prefix after which all clocks have small steps.
  have hsmall : ∀ᶠ n in atTop, ∀ i, d n ω i ≤ 1 := by
    apply eventually_all.mpr
    intro i
    obtain ⟨N,hN,_⟩ := (ha i).tail
    filter_upwards [(hv i).eventually (eventually_ge_atTop N)] with n hn
    unfold d visitStep
    split
    · simpa only [Nat.sub_add_cancel hn] using hN (visits V n ω i - N)
    · exact zero_le_one
  obtain ⟨N,hN⟩ := eventually_atTop.1 hsmall
  have hs (i) : Tendsto (fun n => ∑ j ∈ Finset.range n, d (j+N) ω i) atTop atTop := by
    have hc : Tendsto (fun n => ∑ j ∈ Finset.range n, d j ω i) atTop atTop := by
      have he (n) : ∑ j ∈ Finset.range n, d j ω i = ∑ j ∈ Finset.range (visits V n ω i), a i j :=
        visit_sum V a id rfl ω i n
      simp_rw [he]
      exact (ha i).divergent.comp (hv i)
    apply tendsto_atTop.2
    intro R
    filter_upwards [((tendsto_add_atTop_iff_nat N).mpr hc).eventually
      (eventually_ge_atTop (R + ∑ j ∈ Finset.range N, d j ω i))] with n hn
    rw [Nat.add_comm n N, Finset.sum_range_add] at hn
    simpa only [Nat.add_comm N] using
      (show R ≤ ∑ j ∈ Finset.range n, d (N+j) ω i by linarith only [hn])
  have hx := async_noise_limit hk hk₁ (fun n => d (n+N) ω) (fun _ _ => hd _ _ _)
    (fun n => hN _ (Nat.le_add_left N n)) hs (fun n => q (n+N) ω - v)
    (fun n => O.mean (q (n+N) ω) - v) (fun n => m (n+N)) (fun n => b (n+N) ω)
    (fun n => hb _ ω) ((O.visit_bounds a q₀ V X v _ ω).2)
    (fun n => by rw [Nat.add_right_comm n 1]; rfl)
    (fun n => hl _) ((tendsto_add_atTop_iff_nat N).mpr hm)
    (fun n i => by rw [Nat.add_right_comm n 1]; exact hstep _ i)
  apply (tendsto_add_atTop_iff_nat N).mp
  simpa only [sub_add_cancel, zero_add] using hx.add_const v

end FiniteOracle
end
end Lemmata.RLModelMismatch
