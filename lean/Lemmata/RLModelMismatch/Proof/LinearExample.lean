module

public import Lemmata.RLModelMismatch.Proof.LinearTD
public import Lemmata.RLModelMismatch.Proof.Example
public import Lemmata.RLModelMismatch.Proof.Independent
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Lemmata.RLModelMismatch.LinearExample
open MeasureTheory Function Filter SignedExample
open scoped RealInnerProductSpace Topology
noncomputable section

variable (p : Set.Ioo (0 : ℝ) 1)

def weights : StateValues (Fin 2) := two p (1 - p)

lemma pos (i) : 0 < weights p i := by
  unfold weights two
  split
  · exact p.property.1
  · exact sub_pos.mpr p.property.2

lemma total : ∑ i, weights p i = 1 := by simp [weights, two, Fin.sum_univ_two]

/-- The exploration action draws a state with probabilities p and 1-p. -/
def iid : Exploration (Fin 2) where
  kernel := fun _ => weights p
  prob := fun _ => ⟨fun i => (pos p i).le, total p⟩
  weight := weights p
  pos := pos p
  total := total p
  stationary := by intro j; rw [← Finset.sum_mul, total, one_mul]

/-- The other action sends both states to zero. -/
def simulator : Simulator (Fin 2) Bool where
  discount := 1/2
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cost := fun i => two 1 2 i.1
  nominal := fun i => if i.2 then weights p else two 1 0
  nominal_prob := by
    rintro ⟨i,a⟩
    cases a
    · constructor
      · intro j; fin_cases j <;> norm_num [two]
      · norm_num [two, Fin.sum_univ_two]
    · exact (iid p).prob i

def exact : Uncertainty (simulator p) where
  trueOffsets := fun _ => zeroRows
  proxyOffsets := fun _ => zeroRows
  true_subset_proxy := fun _ => Set.Subset.rfl
  true_prob := fun i u hu => by
    rw [show u = 0 from hu, add_zero]; exact (simulator p).nominal_prob i

def policy : Fin 2 → Bool := fun _ => false

abbrev Params := EuclideanSpace ℝ (Fin 2)

def φ (_ : Fin 2) : Params := WithLp.toLp 2 (two 1 1)

def rep (x : ℝ) : Params := (x / 2) • φ 0

def K := (features φ).range

def F := (iid p).projectedStep (exact p) policy K

def level : ℝ := 4 - 2 * p.val

lemma constant (x : Params) (i : Fin 2) : features φ x i = features φ x 0 := rfl

lemma rep_value (x : ℝ) : features φ (rep x) = fun _ => x := by
  funext i
  change ⟪φ 0, (x/2) • φ 0⟫ = x
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq]
  norm_num [φ, two, Fin.sum_univ_two]

lemma project (x : StateValues (Fin 2)) :
    (iid p).project K x = fun _ => p.val * x 0 + (1 - p.val) * x 1 := by
  let y := fun _ : Fin 2 => p.val * x 0 + (1 - p.val) * x 1
  let L := K.map (iid p).scale.toLinearMap
  apply (iid p).scale.injective
  rw [Exploration.project, LinearEquiv.apply_symm_apply]
  change L.starProjection ((iid p).scale x) = (iid p).scale y
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · exact ⟨y,⟨rep _, rep_value _⟩,rfl⟩
  · rintro _ ⟨_,⟨θ,rfl⟩,rfl⟩
    change ⟪(iid p).scale x - (iid p).scale y, (iid p).scale (features φ θ)⟫ = 0
    rw [← map_sub, Exploration.scale_inner, Fin.sum_univ_two, constant θ 1]
    norm_num [iid, weights, two, y]; ring

lemma F_value (x : StateValues (Fin 2)) : F p x = fun _ => 2 - p.val + x 0 / 2 := by
  rw [F, Exploration.projectedStep, project]
  funext i
  simp [Simulator.bellmanPolicy, Simulator.bellmanRows_apply, exact, simulator, policy,
    SignedExample.support_zero, rowDot, two]; ring

/-- The projected map can expand ambient inputs, but contracts on the
representable subspace. This suffices for ordinary TD. -/
theorem restricted_contraction :
    (p.val < 1/4 → ∃ x, (iid p).wNorm x < (iid p).wNorm (F p x - F p 0)) ∧
    ∀ x ∈ K, ∀ y ∈ K, (iid p).wNorm (F p x - F p y) ≤ (1/2) * (iid p).wNorm (x-y) := by
  constructor
  · intro hp
    refine ⟨two 1 0, ?_⟩
    rw [← sq_lt_sq₀ ((iid p).wNorm_nonneg _) ((iid p).wNorm_nonneg _), Exploration.wNorm_sq,
      Exploration.wNorm_sq, F_value, F_value]
    norm_num [iid, weights, two, Fin.sum_univ_two]; linarith
  · rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    have he : F p (features φ x) - F p (features φ y) =
        (1/2 : ℝ) • (features φ x - features φ y) := by
      rw [F_value, F_value]; funext i
      rw [Pi.sub_apply, Pi.smul_apply, Pi.sub_apply, constant x i, constant y i, smul_eq_mul]
      ring
    rw [he, Exploration.wNorm_smul _ (by norm_num : (0:ℝ) ≤ 1/2)]

/-- Nonunique coefficients, a unique projected value, and nonzero error even
without model mismatch. -/
theorem solutions : (exact p).policyValue policy = two 2 3 ∧
    (∀ θ, IsFixedPt (F p) (features φ θ) ↔ features φ θ = fun _ => level p) ∧
    (∃ w, w ≠ rep (level p) ∧ IsFixedPt (F p) (features φ w)) := by
  have he (θ) : IsFixedPt (F p) (features φ θ) ↔ features φ θ = fun _ => level p := by
    rw [IsFixedPt, F_value]
    constructor
    · intro h
      funext i
      rw [constant θ i]
      have h₀ := congrFun h 0
      unfold level; linarith only [h₀]
    · intro h; rw [h]; funext i; unfold level; ring
  refine ⟨?_,he,WithLp.toLp 2 (two (level p) 0),?_,(he _).mpr ?_⟩
  · symm; apply ((exact p).true_policy_contracting policy).fixedPoint_unique
    funext i
    rw [Simulator.bellmanPolicy, Simulator.bellmanRows_apply]
    fin_cases i <;> norm_num [exact, simulator, policy, SignedExample.support_zero, rowDot, two, Fin.sum_univ_two]
  · intro h
    have h₁ := congrArg (fun z : Params => z 1) h
    norm_num [rep, φ, two, level] at h₁
    linarith [p.property.2]
  · funext i
    change ⟪φ i, (WithLp.toLp 2 (two (level p) 0) : Params)⟫ = level p
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    norm_num [φ, two]

/-- The restricted contraction coefficient stays at 1/2 while the amplification
of best-approximation error is exactly 1 / sqrt(p). -/
theorem error_ratio : (
    let v := (exact p).policyValue policy
    let u := features φ (rep (level p))
    let e := (iid p).wNorm (u - v)
    let r := (iid p).wNorm (v - (iid p).project K v)
    e ^ 2 = 1 - p.val ∧ r ^ 2 = p.val * (1 - p.val) ∧ 0 < r ∧ e / r = 1 / Real.sqrt p.val) := by
  intro v u e r
  have he : e ^ 2 = 1 - p.val := by
    unfold e u v
    rw [Exploration.wNorm_sq, rep_value, (solutions p).1]
    norm_num [iid, weights, two, level, Fin.sum_univ_two]; ring
  have hr : r ^ 2 = p.val * (1 - p.val) := by
    unfold r v
    rw [Exploration.wNorm_sq, project, (solutions p).1]
    norm_num [iid, weights, two, Fin.sum_univ_two]; ring
  have hp := p.property.1
  have hr₀ : 0 < r := by
    have h : 0 ≤ r := (iid p).wNorm_nonneg _
    nlinarith only [h, hr, mul_pos hp (sub_pos.mpr p.property.2)]
  refine ⟨he,hr,hr₀,?_⟩
  rw [div_eq_div_iff hr₀.ne' (Real.sqrt_pos.mpr hp).ne', one_mul,
    ← sq_eq_sq₀ (mul_nonneg ((iid p).wNorm_nonneg _) (Real.sqrt_nonneg _)) hr₀.le,
    mul_pow, he, hr, Real.sq_sqrt hp.le, mul_comm]

/-- This family attains the residual bound for restricted contractions. -/
theorem residual_equality : (
    let v := (exact p).policyValue policy
    let u := features φ (rep (level p))
    let z := (iid p).project K v
    let s := (iid p).wNorm (F p z - z)
    s = (1 - p.val) / 2 ∧
      (iid p).wNorm (u - v) ^ 2 = (iid p).wNorm (v - z) ^ 2 + (s / (1 - 1/2)) ^ 2) := by
  intro v u z s
  have hs : s = (1 - p.val) / 2 := by
    have h : F p z - z = fun _ => (1 - p.val) / 2 := by
      unfold z v; rw [F_value, project, (solutions p).1]; funext i
      norm_num [two]; ring
    unfold s
    rw [h, Exploration.wNorm_const _ (div_nonneg (sub_nonneg.mpr p.property.2.le) (by norm_num))]
  refine ⟨hs,?_⟩
  unfold u z v
  rw [hs, (error_ratio p).1, (error_ratio p).2.1]; ring

/-- The factor 1/sqrt(p) can exceed any prescribed constant. -/
theorem unbounded_amplification (B : ℝ) (hB : 0 ≤ B) :
    ∃ q : Set.Ioo (0 : ℝ) 1, q.val < 1/4 ∧
      (iid q).wNorm (features φ (rep (level q)) - (exact q).policyValue policy) >
        B * (iid q).wNorm ((exact q).policyValue policy - (iid q).project K ((exact q).policyValue policy)) := by
  let q : Set.Ioo (0 : ℝ) 1 := ⟨1 / (5 + B^2), by positivity,
    (div_lt_one (by positivity)).mpr (by nlinarith)⟩
  have hq : q.val < 1/4 := by
    change 1 / (5 + B^2) < _
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  obtain ⟨_,_,hr,he⟩ := error_ratio q
  refine ⟨q,hq,(lt_div_iff₀ hr).mp ?_⟩
  rw [he, lt_div_iff₀ (Real.sqrt_pos.mpr q.property.1),
    ← sq_lt_sq₀ (mul_nonneg hB (Real.sqrt_nonneg q.val)) (by norm_num : (0:ℝ) ≤ 1),
    mul_pow, Real.sq_sqrt q.property.1.le, one_pow]
  change B ^ 2 * (1 / (5 + B ^ 2)) < 1
  rw [← mul_div_assoc, div_lt_one (by positivity)]; linarith

/-- Even for the on-policy action with a strictly positive stationary kernel,
no sequence of constant predictions can converge to the true value. -/
theorem on_policy_failure : (
    let π : Fin 2 → Bool := fun _ => true
    (∀ i, (simulator p).nominal (i,π i) = (iid p).kernel i) ∧
      (exact p).policyValue π = two (3-p.val) (4-p.val) ∧
      ∀ x : ℕ → StateValues (Fin 2), (∀ n, x n 0 = x n 1) →
        ¬ Tendsto x atTop (𝓝 ((exact p).policyValue π))) := by
  intro π
  have he : (exact p).policyValue π = two (3-p.val) (4-p.val) := by
    symm; apply ((exact p).true_policy_contracting π).fixedPoint_unique
    funext i
    rw [Simulator.bellmanPolicy, Simulator.bellmanRows_apply]
    fin_cases i <;> norm_num [exact, simulator, π, SignedExample.support_zero, rowDot, two,
      Fin.sum_univ_two, weights] <;> ring
  refine ⟨fun _ => rfl,he,fun x hx ht => ?_⟩
  have h₀ := tendsto_pi_nhds.mp ht 0
  simp only [hx] at h₀
  have h := tendsto_nhds_unique h₀ (tendsto_pi_nhds.mp ht 1)
  norm_num [he, two] at h

lemma step_agrees (π : Fin 2 → Bool) (x : StateValues (Fin 2)) (hx : x ∈ K) :
    (iid p).projectedStep (exact p) π K x = F p x := by
  obtain ⟨θ,rfl⟩ := hx
  unfold F Exploration.projectedStep
  congr 1
  funext i
  rw [Simulator.bellmanPolicy, Simulator.bellmanPolicy, Simulator.bellmanRows_apply,
    Simulator.bellmanRows_apply]
  cases h : π i <;> norm_num [simulator, policy, exact, rowDot, two, Fin.sum_univ_two,
    weights, constant θ 1]
  ring

/-- With independent transitions and harmonic steps the unpreconditioned
iteration from zero selects the equal split (2-p,2-p) almost surely. -/
theorem independent_limit (π : Fin 2 → Bool) : (
    let μ := productLaw (fun _ : Unit => (iid p).pairLaw (simulator p) π)
      (fun _ => (iid p).pairLaw_prob π)
    let θ := linearTD φ (exact p) π (fun n => 1 / (n + 1 : ℝ)) 0
      (fun n (ω : ℕ × Unit → Fin 2 × Fin 2) => ω (n,()))
    ∀ᵐ ω ∂μ, Tendsto (fun n => θ n ω) atTop (𝓝 (rep (level p))) ∧
      Tendsto (fun n => features φ (θ n ω)) atTop (𝓝 (fun _ => level p))) := by
  have hX := (product_sampling (fun _ : Unit => (iid p).pairLaw (simulator p) π)
    (fun _ => (iid p).pairLaw_prob π)).2
  obtain ⟨v,hv,hm,ht⟩ := (iid p).linearTD_limit (φ := φ) (C := exact p)
    (X := fun n (ω : ℕ × Unit → Fin 2 × Fin 2) => ω (n,())) 0 hX RobbinsMonro.harmonic
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (fun x hx y hy => by
      change (iid p).wNorm ((iid p).projectedStep (exact p) π K x - (iid p).projectedStep (exact p) π K y) ≤ _
      rw [step_agrees p π x hx, step_agrees p π y hy]; exact (restricted_contraction p).2 x hx y hy)
  have hv' := ((solutions p).2.1 v).mp ((step_agrees p π (features φ v) ⟨v,rfl⟩).symm.trans hv.eq)
  let w := rep (level p)
  have he := hm w ((step_agrees p π (features φ w) ⟨w,rfl⟩).trans
    (((solutions p).2.1 w).mpr (rep_value _)).eq)
  rw [zero_sub, zero_sub, norm_neg, norm_neg] at he
  have ho : ⟪w,v-w⟫ = 0 := by
    have h : features φ (v-w) = 0 := by rw [map_sub, hv', show features φ w = _ from rep_value _, sub_self]
    unfold w rep; rw [real_inner_smul_left]
    exact mul_eq_zero_of_right _ (congrFun h 0)
  have h := norm_add_sq_real w (v-w)
  rw [add_sub_cancel, ho, mul_zero, add_zero] at h
  have heq : v = w := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v-w)]))
  rw [heq] at ht hv'
  rw [hv'] at ht
  exact ht

end
end Lemmata.RLModelMismatch.LinearExample
