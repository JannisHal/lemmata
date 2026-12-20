module

public import Lemmata.RLModelMismatch.Proof.Policy

@[expose] public section

namespace Lemmata.RLModelMismatch
open Function Filter
open scoped Topology
noncomputable section

variable {S A : Type*} [Fintype A] [Nonempty A]

/-- The extra continuation cost of a uniform action rather than a greedy one. -/
def explorationGap (q : QTable S A) (s : S) : ℝ :=
  (∑ a : A, (q (s, a) - greedyValues q s)) / Fintype.card A

lemma explorationGap_nonneg (q : QTable S A) (s : S) : 0 ≤ explorationGap q s :=
  div_nonneg (Finset.sum_nonneg fun a _ => sub_nonneg.mpr (greedyValues_le q s a)) (by positivity)

variable [Fintype S]

theorem explorationGap_lipschitz (q w : QTable S A) :
    ‖explorationGap q - explorationGap w‖ ≤ 2 * ‖q - w‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro s
  rw [Pi.sub_apply, explorationGap, explorationGap, ← sub_div, ← Finset.sum_sub_distrib,
    Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < (Fintype.card A : ℝ)),
    div_le_iff₀ (by positivity)]
  apply le_trans (Finset.abs_sum_le_sum_abs ..)
  calc
    _ ≤ ∑ _a : A, 2 * ‖q - w‖ := by
      apply Finset.sum_le_sum
      intro a _
      have h := (norm_le_pi_norm (greedyValues q - greedyValues w) s).trans
        (greedyValues_nonexpansive q w)
      have ht := norm_le_pi_norm (q - w) (s, a)
      simp only [Pi.sub_apply, Real.norm_eq_abs, abs_le] at ht h ⊢
      constructor <;> linarith
    _ = _ := by simp [mul_comm]

namespace Simulator
variable (M : Simulator S A) (U : S × A → RowSet S)

/-- Equation (40): only the sampled action is exploratory. The support still uses the minimum. -/
def sarsaTarget (q : QTable S A) (i : S × A) (j : S) (a : A) : ℝ :=
  M.cost i + M.discount * ((U i).support (greedyValues q) + q (j, a))

/-- The δ-greedy mean is the proxy Q-map plus a nonnegative correction. -/
def sarsaMean (δ : ℝ) (q : QTable S A) : QTable S A :=
  M.bellmanQ U q + fun i => M.discount * δ * rowDot (M.nominal i) (explorationGap q)

theorem sarsa_mean_eq (δ : ℝ) (q : QTable S A) (i : S × A) {π : S → A} (hπ : IsGreedy π q) :
    (∑ j, M.nominal i j * ((1 - δ) * M.sarsaTarget U q i j (π j) +
      δ * ((∑ a, M.sarsaTarget U q i j a) / Fintype.card A))) = M.sarsaMean U δ q i := by
  let r := M.cost i + M.discount * (U i).support (greedyValues q)
  have he (j : S) (a : A) : M.sarsaTarget U q i j a =
      (r + M.discount * greedyValues q j) + M.discount * (q (j, a) - greedyValues q j) := by
    unfold sarsaTarget r; ring
  have hc : (Fintype.card A : ℝ) ≠ 0 := by positivity
  calc
    _ = ∑ j, (M.nominal i j * r + M.discount * (M.nominal i j * greedyValues q j) +
        M.discount * δ * (M.nominal i j * explorationGap q j)) := by
      apply Finset.sum_congr rfl
      intro j _
      simp_rw [he]
      rw [hπ j, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum, explorationGap]
      field_simp
      ring
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, (M.nominal_prob i).2,
        sarsaMean, Pi.add_apply, bellmanQ, bellmanRows_apply, rowDot]
      unfold r
      ring

lemma sarsa_lipschitz {δ L : ℝ} (hδ : 0 ≤ δ)
    (hL : ∀ q w, ‖M.bellmanQ U q - M.bellmanQ U w‖ ≤ L * ‖q - w‖) (q w : QTable S A) :
    ‖M.sarsaMean U δ q - M.sarsaMean U δ w‖ ≤ (L + 2 * M.discount * δ) * ‖q - w‖ := by
  unfold sarsaMean
  rw [add_sub_add_comm, add_mul]
  apply (norm_add_le ..).trans
  refine add_le_add (hL q w) ?_
  have hd := M.discount_nonneg
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs, ← mul_sub, ← rowDot_sub_right, abs_mul,
    abs_of_nonneg (mul_nonneg hd hδ)]
  have h := abs_rowDot_le (M.nominal i) (explorationGap q - explorationGap w)
  rw [rowL1_eq_one (M.nominal_prob i), one_mul] at h
  exact (mul_le_mul_of_nonneg_left (h.trans (explorationGap_lipschitz q w))
    (mul_nonneg hd hδ)).trans_eq (by ring)

end Simulator

namespace Uncertainty
variable {M : Simulator S A} (C : Uncertainty M)

/-- A fixed exploration rate can be budgeted separately from the model discrepancy. -/
theorem sarsa_contraction {β δ : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (hδ : 0 ≤ δ) (hk : M.discount * (1 + β + 2 * δ) < 1) :
    ContractingWith (⟨M.discount * (1 + β + 2 * δ),
      mul_nonneg M.discount_nonneg (by positivity)⟩ : NNReal) (M.sarsaMean C.proxyOffsets δ) := by
  have hd := M.discount_nonneg
  have hp := C.proxy_q_contracting hβ hnear (by nlinarith)
  refine ⟨hk, LipschitzWith.of_dist_le_mul fun q w => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  have hL : ∀ q w, ‖M.bellmanQ C.proxyOffsets q - M.bellmanQ C.proxyOffsets w‖ ≤
      M.discount * (1 + β) * ‖q - w‖ := by
    intro q w
    simpa only [dist_eq_norm] using! hp.2.dist_le_mul q w
  exact (M.sarsa_lipschitz _ hδ hL q w).trans_eq (by change _ = M.discount * _ * _; ring)

/-- Replacement for the mean-map part of Corollary 3.6. It is the true policy's
supersolution that matters, not monotonicity of the exploratory operator. -/
theorem sarsa_bias {β δ : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (hδ : 0 ≤ δ) (hk : M.discount * (1 + β + 2 * δ) < 1)
    {q : QTable S A} (hq : IsFixedPt (M.sarsaMean C.proxyOffsets δ) q) :
    M.bellmanQ C.trueOffsets q ≤ q ∧
    ‖q - C.robustQ‖ ≤ M.discount * (β + 2 * δ) * ‖C.robustQ‖ /
      (1 - M.discount * (1 + β + 2 * δ)) := by
  have hd := M.discount_nonneg
  have upper (u : QTable S A) (i : S × A) :
      M.bellmanQ C.trueOffsets u i ≤ M.sarsaMean C.proxyOffsets δ u i := by
    apply (sub_nonneg.mp (C.bellmanQ_gap hβ hnear u i).1).trans
    apply le_add_of_nonneg_right
    exact mul_nonneg (mul_nonneg hd hδ) (Finset.sum_nonneg fun j _ =>
      mul_nonneg ((M.nominal_prob i).1 j) (explorationGap_nonneg u j))
  refine ⟨fun i => (upper q i).trans (congrFun hq.eq i).le, ?_⟩
  have hr : ‖M.sarsaMean C.proxyOffsets δ C.robustQ - C.robustQ‖ ≤
      M.discount * (β + 2 * δ) * ‖C.robustQ‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hl := upper C.robustQ i
    have hu := (C.bellmanQ_gap hβ hnear C.robustQ i).2
    rw [C.robustQ_fixed.eq] at hl hu
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hl)]
    have he : explorationGap (0 : QTable S A) = 0 := by ext; simp [explorationGap]
    have h := explorationGap_lipschitz C.robustQ 0
    rw [he, sub_zero, sub_zero] at h
    have ht := (le_abs_self _).trans (abs_rowDot_le (M.nominal i) (explorationGap C.robustQ))
    rw [rowL1_eq_one (M.nominal_prob i), one_mul] at ht
    rw [Simulator.sarsaMean, Pi.add_apply]
    linarith only [hu, mul_le_mul_of_nonneg_left (ht.trans h) (mul_nonneg hd hδ)]
  rw [← dist_eq_norm, dist_comm]
  apply ((C.sarsa_contraction hβ hnear hδ hk).dist_le_of_fixedPoint _ hq).trans
  apply (div_le_div_iff_of_pos_right (sub_pos.mpr hk)).mpr
  rwa [dist_comm, dist_eq_norm]

/-- The deterministic exploratory iteration converges, with an explicit guarantee
for the policy obtained by greedy extraction from its limit. -/
theorem sarsa_mean_policy_limit {β δ : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (hδ : 0 ≤ δ) (hk : M.discount * (1 + β + 2 * δ) < 1) : (
    let F := M.sarsaMean C.proxyOffsets δ
    ∃ q, IsFixedPt F q ∧ (∀ w, IsFixedPt F w → w = q) ∧
      (∀ x, Tendsto (fun n => F^[n] x) atTop (𝓝 q)) ∧
      ∀ π, IsGreedy π q → ‖C.policyQ π - C.robustQ‖ ≤
        M.discount * (M.discount * (β + 2 * δ) * ‖C.robustQ‖ /
          (1 - M.discount * (1 + β + 2 * δ)))) := by
  have hc := C.sarsa_contraction hβ hnear hδ hk
  refine ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt, fun _ hw => hc.fixedPoint_unique hw,
    hc.tendsto_iterate_fixedPoint, ?_⟩
  intro π hπ
  obtain ⟨hs, he⟩ := C.sarsa_bias hβ hnear hδ hk hc.fixedPoint_isFixedPt
  obtain ⟨hv, hq⟩ := C.supersolution_policy_loss C.robustQ_fixed hs hπ
  exact hq.trans (mul_le_mul_of_nonneg_left (hv.trans he) M.discount_nonneg)

end Uncertainty

namespace SarsaExample

/-- A single self-loop, no uncertainty, actions costing 0 and 1. -/
def model (d : ℝ) (hd : 0 < d) (hd₁ : d < 1) : Simulator Unit Bool where
  discount := d
  discount_nonneg := hd.le
  discount_lt_one := hd₁
  nominal := fun _ _ => 1
  nominal_prob := fun _ => ⟨fun _ => zero_le_one, by simp⟩
  cost := fun i => if i.2 then 1 else 0

def zeroOffsets (_ : Unit × Bool) : RowSet Unit :=
  ⟨{0}, Set.singleton_nonempty _, isCompact_singleton⟩

def table (b : ℝ) : QTable Unit Bool := fun i => if i.2 then b + 1 else b

private lemma greedy (b : ℝ) : greedyValues (table b) = fun _ => b := by
  funext i
  refine le_antisymm (greedyValues_le (table b) i false) ?_
  obtain ⟨a, ha⟩ := exists_greedy_action (table b) i
  rw [← ha]
  cases a <;> simp [table]

private lemma support (i : Unit × Bool) (v : Unit → ℝ) : (zeroOffsets i).support v = 0 := by
  obtain ⟨p, hp, he⟩ := (zeroOffsets i).exists_support v
  have h : p = 0 := by simpa [zeroOffsets] using hp
  simp [he, h, rowDot]

private lemma mean_eq {d : ℝ} (hd : 0 < d) (hd₁ : d < 1) (δ b : ℝ) :
    (model d hd hd₁).sarsaMean zeroOffsets δ (table b) = table (d * (b + δ / 2)) := by
  funext i
  obtain ⟨_, a⟩ := i
  cases a <;> simp [Simulator.sarsaMean, Simulator.bellmanQ, Simulator.bellmanRows_apply,
    support, explorationGap, greedy, rowDot, model, table] <;> ring

/-- Corollary 3.6 at zero mismatch: fixed exploration moves the optimum and
produces a positive common shift in the mean fixed point. -/
theorem shifted_fixed_point {d δ : ℝ} (hd : 0 < d) (hd₁ : d < 1) (hδ : 0 < δ) : (
    let M := model d hd hd₁
    let b := d * δ / (2 * (1 - d))
    IsFixedPt (M.bellmanQ zeroOffsets) (table 0) ∧
    ¬IsFixedPt (M.sarsaMean zeroOffsets δ) (table 0) ∧
    0 < b ∧ IsFixedPt (M.sarsaMean zeroOffsets δ) (table b)) := by
  have hp := sub_pos.mpr hd₁
  refine ⟨?_, ?_, by positivity, ?_⟩
  · funext i
    simpa [Simulator.sarsaMean] using congrFun (mean_eq hd hd₁ 0 0) i
  · intro h
    have he := (mean_eq hd hd₁ δ 0).symm.trans h.eq
    have he' : d * (0 + δ / 2) = 0 := congrFun he ((), false)
    exact (by positivity : 0 < d * (0 + δ / 2)).ne' he'
  · apply (mean_eq hd hd₁ δ _).trans
    congr 1
    field_simp
    ring

/-- At δ=1 the two coordinates can sample opposite actions using a single fair bit.
The sum of their errors stays positive on every path, regardless of the bits. -/
theorem paired_failure {d : ℝ} (hd : 0 < d) (hd₁ : d < 1)
    (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (ha₁ : ∀ n, a n ≤ 1) (hfirst : a 0 = 1)
    (bit : ℕ → Bool) (q : ℕ → QTable Unit Bool) (hinit : q 0 = table 0)
    (hstep : ∀ n i, q (n + 1) ((), i) = (1 - a n) * q n ((), i) + a n *
      (model d hd hd₁).sarsaTarget zeroOffsets (q n) ((), i) () (if i then !(bit n) else bit n)) :
    (∀ n, 1 + d ≤ q (n + 1) ((), false) + q (n + 1) ((), true)) ∧
    ¬Tendsto q atTop (𝓝 (table 0)) := by
  let s := fun n => q n ((), false) + q n ((), true)
  have he (n : ℕ) : s (n + 1) = (1 - a n) * s n + a n * (1 + d * s n) := by
    unfold s
    rw [hstep, hstep]
    cases bit n <;> simp [Simulator.sarsaTarget, support, model] <;> ring
  have hl : ∀ n, 1 + d ≤ s (n + 1) := by
    intro n
    induction n with
    | zero => rw [he, hfirst]; simp [s, hinit, table]
    | succ n ih =>
      rw [he]
      have ht : 1 + d ≤ 1 + d * s (n + 1) := by nlinarith
      linarith only [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr (ha₁ (n + 1))),
        mul_le_mul_of_nonneg_left ht (ha (n + 1))]
  refine ⟨hl, ?_⟩
  intro ht
  have ht' : Tendsto s atTop (𝓝 (0 + (0 + 1))) :=
    (tendsto_pi_nhds.mp ht ((), false)).add (tendsto_pi_nhds.mp ht ((), true))
  have h := ge_of_tendsto (ht'.comp (tendsto_add_atTop_nat 1)) (Eventually.of_forall hl)
  linarith

end SarsaExample
end
end Lemmata.RLModelMismatch
