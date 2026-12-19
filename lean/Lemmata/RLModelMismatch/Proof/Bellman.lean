module

public import Lemmata.RLModelMismatch.Proof.Rows

@[expose] public section

namespace Lemmata.RLModelMismatch

open Function Filter
open scoped Topology

variable {S A : Type*} [Fintype A] [Nonempty A]

lemma greedyValues_le (q : QTable S A) (s : S) (a : A) : greedyValues q s ≤ q (s, a) :=
  Finset.inf'_le _ (Finset.mem_univ a)

lemma exists_greedy_action (q : QTable S A) (s : S) : ∃ a : A, q (s, a) = greedyValues q s := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun a : A => q (s, a))
  exact ⟨a, ha.symm⟩

/-- Finite nonempty action sets admit a stationary greedy selector, with arbitrary ties. -/
theorem exists_greedy (q : QTable S A) : ∃ π : S → A, IsGreedy π q := by
  classical
  exact ⟨fun s => (exists_greedy_action q s).choose,
    fun s => (exists_greedy_action q s).choose_spec⟩

lemma greedyValues_mono : Monotone (greedyValues (S := S) (A := A)) := by
  intro q w hqw s
  obtain ⟨a, ha⟩ := exists_greedy_action w s
  rw [← ha]
  exact (greedyValues_le q s a).trans (hqw (s, a))

variable [Fintype S]

private lemma greedyValues_sub_le (q w : QTable S A) (s : S) :
    greedyValues q s - greedyValues w s ≤ ‖q - w‖ := by
  obtain ⟨a, ha⟩ := exists_greedy_action w s
  calc
    greedyValues q s - greedyValues w s ≤ q (s, a) - w (s, a) := by
      rw [← ha]; exact sub_le_sub_right (greedyValues_le q s a) _
    _ ≤ |q (s, a) - w (s, a)| := le_abs_self _
    _ ≤ ‖q - w‖ := by simpa only [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (q - w) (s, a)

/-- Taking the minimum along the action coordinate is nonexpansive in the sup norm. -/
theorem greedyValues_nonexpansive (q w : QTable S A) : ‖greedyValues q - greedyValues w‖ ≤ ‖q - w‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
  refine ⟨?_, greedyValues_sub_le q w s⟩
  have h := greedyValues_sub_le w q s
  rw [norm_sub_rev w q] at h
  linarith only [h]

omit [Fintype S] in
@[simp] lemma greedyValues_zero : greedyValues (0 : QTable S A) = 0 := by
  funext s
  obtain ⟨a, ha⟩ := exists_greedy_action (0 : QTable S A) s
  exact ha.symm

lemma norm_greedyValues_le (q : QTable S A) : ‖greedyValues q‖ ≤ ‖q‖ := by
  simpa only [greedyValues_zero, sub_zero] using greedyValues_nonexpansive q 0

namespace Simulator

variable (M : Simulator S A) (U : S × A → RowSet S)

omit [Fintype A] [Nonempty A] in
lemma bellmanRows_apply (v : StateValues S) (i : S × A) : M.bellmanRows U v i =
    M.cost i + M.discount * (rowDot (M.nominal i) v + (U i).support v) := by
  unfold bellmanRows
  rw [RowSet.support_translate]

omit [Fintype A] [Nonempty A] in
/-- Monotonicity is only used for families of nonnegative translated rows. -/
lemma bellmanRows_mono (h : ∀ i, ∀ p ∈ ((U i).translate (M.nominal i)).carrier, ∀ j, 0 ≤ p j) :
    Monotone (M.bellmanRows U) := by
  intro v w hvw i
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (((U i).translate (M.nominal i)).support_mono_vector (h i) hvw) M.discount_nonneg)

omit [Nonempty A] in
/-- The state-action Bellman evaluation has modulus `discount * L` when `L` bounds the
absolute mass of every translated row. -/
theorem bellmanRows_lipschitz {L : ℝ} (hL : 0 ≤ L)
    (hmass : ∀ i, ∀ p ∈ ((U i).translate (M.nominal i)).carrier, rowL1 p ≤ L)
    (v w : StateValues S) : ‖M.bellmanRows U v - M.bellmanRows U w‖ ≤ M.discount * L * ‖v - w‖ := by
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg M.discount_nonneg hL) (norm_nonneg _))).mpr
  intro i
  let R := (U i).translate (M.nominal i)
  have hd : M.bellmanRows U v i - M.bellmanRows U w i =
      M.discount * (R.support v - R.support w) := by
    change M.cost i + M.discount * R.support v - (M.cost i + M.discount * R.support w) = _
    ring
  rw [Pi.sub_apply, Real.norm_eq_abs, hd, abs_mul, abs_of_nonneg M.discount_nonneg, mul_assoc]
  exact mul_le_mul_of_nonneg_left (R.support_lipschitz (hmass i) v w) M.discount_nonneg

lemma bellmanQ_lipschitz {L : ℝ} (hL : 0 ≤ L)
    (hmass : ∀ i, ∀ p ∈ ((U i).translate (M.nominal i)).carrier, rowL1 p ≤ L) (q w : QTable S A) :
    ‖M.bellmanQ U q - M.bellmanQ U w‖ ≤ M.discount * L * ‖q - w‖ := by
  exact (M.bellmanRows_lipschitz U hL hmass _ _).trans
    (mul_le_mul_of_nonneg_left (greedyValues_nonexpansive q w) (mul_nonneg M.discount_nonneg hL))

omit [Nonempty A] in
lemma bellmanPolicy_lipschitz {L : ℝ} (hL : 0 ≤ L)
    (hmass : ∀ i, ∀ p ∈ ((U i).translate (M.nominal i)).carrier, rowL1 p ≤ L)
    (π : S → A) (v w : StateValues S) :
    ‖M.bellmanPolicy U π v - M.bellmanPolicy U π w‖ ≤ M.discount * L * ‖v - w‖ := by
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (mul_nonneg M.discount_nonneg hL) (norm_nonneg _))).mpr
  intro s
  exact (norm_le_pi_norm (M.bellmanRows U v - M.bellmanRows U w) (s, π s)).trans
    (M.bellmanRows_lipschitz U hL hmass v w)

end Simulator

namespace Uncertainty

variable {M : Simulator S A} (C : Uncertainty M)

omit [Fintype A] [Nonempty A] in
lemma true_rows_prob (i : S × A) {p : StateValues S}
    (hp : p ∈ ((C.trueOffsets i).translate (M.nominal i)).carrier) : IsProbabilityRow p := by
  obtain ⟨u, hu, rfl⟩ := hp
  exact C.true_prob i u hu

omit [Fintype A] [Nonempty A] in
lemma true_mass (i : S × A) (p : StateValues S)
    (hp : p ∈ ((C.trueOffsets i).translate (M.nominal i)).carrier) : rowL1 p ≤ 1 :=
  (rowL1_eq_one (C.true_rows_prob i hp)).le

omit [Fintype A] [Nonempty A] in
lemma true_rows_mono : Monotone (M.bellmanRows C.trueOffsets) :=
  M.bellmanRows_mono C.trueOffsets fun i _ hp => (C.true_rows_prob i hp).1

lemma true_q_mono : Monotone (M.bellmanQ C.trueOffsets) := C.true_rows_mono.comp greedyValues_mono

/-- The true Bellman map contracts with the discount factor. -/
theorem true_q_contracting : ContractingWith (⟨M.discount, M.discount_nonneg⟩ : NNReal)
    (M.bellmanQ C.trueOffsets) := by
  refine ⟨M.discount_lt_one, LipschitzWith.of_dist_le_mul fun q w => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖M.bellmanQ C.trueOffsets q - M.bellmanQ C.trueOffsets w‖ ≤ M.discount * ‖q - w‖
  simpa only [mul_one] using
    M.bellmanQ_lipschitz C.trueOffsets (show 0 ≤ (1 : ℝ) by norm_num) C.true_mass q w

/-- The proxy contracts with the paper's `discount * (1 + β)` modulus, without assuming that
its translated rows are probabilities. -/
theorem proxy_q_contracting {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (hsmall : M.discount * (1 + β) < 1) :
    ContractingWith (⟨M.discount * (1 + β), mul_nonneg M.discount_nonneg (by positivity)⟩ : NNReal)
      (M.bellmanQ C.proxyOffsets) := by
  refine ⟨hsmall, LipschitzWith.of_dist_le_mul fun q w => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  change ‖M.bellmanQ C.proxyOffsets q - M.bellmanQ C.proxyOffsets w‖ ≤
    M.discount * (1 + β) * ‖q - w‖
  exact M.bellmanQ_lipschitz C.proxyOffsets (show 0 ≤ 1 + β by positivity)
      (fun i _ hp => (C.trueOffsets i).translate_proxy_mass (C.proxyOffsets i) (M.nominal i)
        (C.true_prob i) (hnear i) hp) q w

/-- The true robust Q-table (as a Bellman fixed point). -/
noncomputable def robustQ : QTable S A := ContractingWith.fixedPoint _ C.true_q_contracting

/-- The proxy Q-table targeted by the sampled method. -/
noncomputable def proxyQ {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (hsmall : M.discount * (1 + β) < 1) : QTable S A :=
  ContractingWith.fixedPoint _ (C.proxy_q_contracting hβ hnear hsmall)

lemma robustQ_fixed : IsFixedPt (M.bellmanQ C.trueOffsets) C.robustQ :=
  C.true_q_contracting.fixedPoint_isFixedPt

lemma proxyQ_fixed {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (hsmall : M.discount * (1 + β) < 1) :
    IsFixedPt (M.bellmanQ C.proxyOffsets) (C.proxyQ hβ hnear hsmall) :=
  (C.proxy_q_contracting hβ hnear hsmall).fixedPoint_isFixedPt

/-- Every deterministic true Bellman iteration tends to its unique fixed point. -/
theorem robustQ_iteration (q₀ : QTable S A) :
    Tendsto (fun n => (M.bellmanQ C.trueOffsets)^[n] q₀) atTop (𝓝 C.robustQ) :=
  C.true_q_contracting.tendsto_iterate_fixedPoint q₀

/-- Deterministic proxy Bellman iteration, not the almost-sure claim for sampled Q-learning. -/
theorem proxyQ_iteration {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (hsmall : M.discount * (1 + β) < 1) (q₀ : QTable S A) :
    Tendsto (fun n => (M.bellmanQ C.proxyOffsets)^[n] q₀) atTop (𝓝 (C.proxyQ hβ hnear hsmall)) :=
  (C.proxy_q_contracting hβ hnear hsmall).tendsto_iterate_fixedPoint q₀

lemma bellmanQ_gap {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β) (q : QTable S A) (i : S × A) :
    0 ≤ M.bellmanQ C.proxyOffsets q i - M.bellmanQ C.trueOffsets q i ∧
    M.bellmanQ C.proxyOffsets q i - M.bellmanQ C.trueOffsets q i ≤ M.discount * β * ‖q‖ := by
  let v := greedyValues q
  have heq : M.bellmanQ C.proxyOffsets q i - M.bellmanQ C.trueOffsets q i =
      M.discount * ((C.proxyOffsets i).support v - (C.trueOffsets i).support v) := by
    change M.bellmanRows C.proxyOffsets v i - M.bellmanRows C.trueOffsets v i = _
    rw [M.bellmanRows_apply, M.bellmanRows_apply]
    ring
  rw [heq]
  obtain ⟨h₀, h₁⟩ := (C.trueOffsets i).support_gap (C.proxyOffsets i) (C.true_subset_proxy i) (hnear i) v
  refine ⟨mul_nonneg M.discount_nonneg h₀, ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left (norm_greedyValues_le q) hβ))
    M.discount_nonneg

lemma bellmanQ_gap_norm {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β) (q : QTable S A) :
    ‖M.bellmanQ C.proxyOffsets q - M.bellmanQ C.trueOffsets q‖ ≤ M.discount * β * ‖q‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg M.discount_nonneg hβ) (norm_nonneg _))).mpr
  intro i
  have h := C.bellmanQ_gap hβ hnear q i
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_of_nonneg h.1]
  exact h.2

/-- The deterministic bias estimate of Theorem 3.3, for any two certified fixed points. -/
theorem proxy_bias {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (hsmall : M.discount * (1 + β) < 1) {q qhat : QTable S A}
    (hq : IsFixedPt (M.bellmanQ C.trueOffsets) q)
    (hhat : IsFixedPt (M.bellmanQ C.proxyOffsets) qhat) :
    ‖qhat - q‖ ≤ M.discount * β * ‖q‖ / (1 - M.discount * (1 + β)) := by
  calc
    ‖qhat - q‖ = dist q qhat := by rw [dist_eq_norm, norm_sub_rev]
    _ ≤ dist q (M.bellmanQ C.proxyOffsets q) / (1 - M.discount * (1 + β)) :=
      (C.proxy_q_contracting hβ hnear hsmall).dist_le_of_fixedPoint q hhat
    _ ≤ _ := by
      apply (div_le_div_iff_of_pos_right (sub_pos.mpr hsmall)).mpr
      rw [dist_eq_norm, norm_sub_rev]
      simpa only [hq.eq] using C.bellmanQ_gap_norm hβ hnear q

end Uncertainty

end Lemmata.RLModelMismatch
