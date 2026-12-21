module

public import Lemmata.RL.SampledDescent
public import Lemmata.RL.ProjectedPG
public import Lemmata.RL.Stationarity
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
Sampled policy gradients. Policies are points of the Euclidean space on state-action pairs.
One observation consists of a state drawn from the normalized occupancy measure, a uniform
action, a successor state, and a state-action pair drawn from the normalized occupancy
measure of that successor. Its conditional law depends on the current policy.
-/

namespace Lemmata.RL
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology
noncomputable section

variable {S A : Type*} [Fintype S] [Fintype A]

/-- Tables as vectors of the Euclidean space on state-action pairs. -/
abbrev PolicyVec (S A : Type*) := EuclideanSpace ℝ (S × A)

/-- The table of a vector. -/
def tab (x : PolicyVec S A) : S → A → ℝ := fun s a => x (s, a)

/-- The vector of a table. -/
def vec (π : S → A → ℝ) : PolicyVec S A := WithLp.toLp 2 (fun i => π i.1 i.2)

omit [Fintype S] [Fintype A] in
@[simp] lemma tab_vec (π : S → A → ℝ) : tab (vec π) = π := rfl

omit [Fintype S] [Fintype A] in
lemma tab_sub (x y : PolicyVec S A) : tab (x - y) = tab x - tab y := by
  funext s a; simp [tab]

lemma inner_tab (x y : PolicyVec S A) : ⟪x, y⟫ = ∑ s, ∑ a, tab x s a * tab y s a := by
  simp [PiLp.inner_apply, tab, Fintype.sum_prod_type, mul_comm]

lemma norm_sq_tab (x : PolicyVec S A) : ‖x‖ ^ 2 = ∑ s, ∑ a, tab x s a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [tab, Fintype.sum_prod_type]

omit [Fintype S] [Fintype A] in
lemma tab_sum {ι : Type*} (t : Finset ι) (f : ι → PolicyVec S A) (s : S) (a : A) :
    tab (∑ i ∈ t, f i) s a = ∑ i ∈ t, tab (f i) s a := by
  simp only [tab, WithLp.ofLp_sum, Finset.sum_apply]

omit [Fintype S] [Fintype A] in
lemma tab_smul (c : ℝ) (x : PolicyVec S A) (s : S) (a : A) : tab (c • x) s a = c * tab x s a := by
  simp [tab]

omit [Fintype S] [Fintype A] in
lemma ext_tab {x y : PolicyVec S A} (h : ∀ s a, tab x s a = tab y s a) : x = y := by
  ext i; exact h i.1 i.2

variable (S A) in
/-- The policies as a subset of the Euclidean space. -/
def policySet : Set (PolicyVec S A) := {x | IsPolicy (tab x)}

omit [Fintype S] in
lemma policySet_convex : Convex ℝ (policySet S A) := by
  intro x hx y hy b c hb hc hbc
  have h := isPolicy_segment hx hy hc (by linarith)
  have he : tab (b • x + c • y) = fun s a => tab x s a + c * (tab y s a - tab x s a) := by
    funext s a
    have hb' : b = 1 - c := by linarith
    simp only [tab, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb']
    ring
  show IsPolicy (tab (b • x + c • y))
  rw [he]; exact h

omit [Fintype S] in
lemma policySet_closed : IsClosed (policySet S A) := by
  have hc (i : S × A) : Continuous fun x : PolicyVec S A => x i :=
    (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : S × A => ℝ) i).continuous
  have he : policySet S A = ⋂ s, ((⋂ a, {x : PolicyVec S A | 0 ≤ x (s, a)}) ∩
      {x | ∑ a, x (s, a) = 1}) := by
    ext x
    simp [policySet, IsPolicy, IsProbabilityRow, tab, Set.mem_iInter, forall_and]
  rw [he]
  exact isClosed_iInter fun s => (isClosed_iInter fun a =>
    isClosed_le continuous_const (hc _)).inter
      (isClosed_eq (continuous_finsetSum _ fun a _ => hc _) continuous_const)

lemma norm_sq_le_of_mem {x : PolicyVec S A} (hx : x ∈ policySet S A) :
    ‖x‖ ^ 2 ≤ Fintype.card S := by
  rw [norm_sq_tab]
  calc ∑ s, ∑ a, tab x s a ^ 2 ≤ ∑ s, ∑ a, tab x s a := Finset.sum_le_sum fun s _ =>
        Finset.sum_le_sum fun a _ => by
          have h0 := (hx s).1 a
          have h1 : tab x s a ≤ 1 := by
            rw [← (hx s).2]
            exact Finset.single_le_sum (f := fun b => tab x s b) (fun b _ => (hx s).1 b)
              (Finset.mem_univ a)
          nlinarith
    _ = Fintype.card S := by simp [(hx _).2]

lemma policySet_compact : IsCompact (policySet S A) := by
  refine Metric.isCompact_of_isClosed_isBounded policySet_closed ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨Real.sqrt (Fintype.card S), ?_⟩
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact Real.le_sqrt_of_sq_le (norm_sq_le_of_mem hx)

omit [Fintype S] in
lemma uniform_isPolicy [Nonempty A] :
    IsPolicy (fun (_ : S) (_ : A) => 1 / (Fintype.card A : ℝ)) := by
  intro s
  refine ⟨fun a => by positivity, ?_⟩
  have : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [Finset.sum_const, Finset.card_univ, this]

omit [Fintype S] in
lemma policySet_nonempty [Nonempty A] : (policySet S A).Nonempty :=
  ⟨vec fun _ _ => 1 / (Fintype.card A : ℝ), uniform_isPolicy⟩

lemma exists_policyProj [Nonempty A] : ∃ Γ, NearestMap (policySet S A) Γ :=
  nearest_exists policySet_nonempty policySet_compact.isComplete policySet_convex

/-- A nearest-point map onto the policies. -/
def policyProj [Nonempty A] : PolicyVec S A → PolicyVec S A := exists_policyProj.choose

lemma policyProj_nearest [Nonempty A] : NearestMap (policySet S A) policyProj :=
  exists_policyProj.choose_spec

open Classical in
/-- The point mass at a state. -/
def pointRow (s : S) : StateValues S := fun s' => if s' = s then 1 else 0

omit [Fintype S] in
open Classical in
lemma pointRow_prob [Fintype S] (s : S) : IsProbabilityRow (pointRow s) :=
  ⟨fun s' => by unfold pointRow; split_ifs <;> norm_num, by simp [pointRow]⟩

namespace MDP
variable (M : MDP S A)

lemma pg_model [Nonempty A] {μ : StateValues S} (hμ : IsProbabilityRow μ) {x y : PolicyVec S A}
    (hx : x ∈ policySet S A) (hy : y ∈ policySet S A) :
    |(M.polCost (tab y) μ - M.optCost μ) - (M.polCost (tab x) μ - M.optCost μ) +
      2 * ⟪vec (fun s a => -(1/2) * M.polGrad (tab x) μ s a), y - x⟫| ≤
    M.discount * Fintype.card A * ‖M.cost‖ / (1 - M.discount) ^ 3 * ‖y - x‖ ^ 2 := by
  have h := M.smooth_sq hx hy hμ
  rw [inner_tab, norm_sq_tab, tab_sub]
  simp only [tab_vec, Pi.sub_apply]
  have he : 2 * ∑ s, ∑ a, -(1/2) * M.polGrad (tab x) μ s a * (tab y s a - tab x s a) =
      -∑ s, ∑ a, M.polGrad (tab x) μ s a * (tab y s a - tab x s a) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  rw [he]
  convert h using 2; ring

/-- The expected cost over the policies as a `ProjectedLoss`: the objective is
`J_μ(π) - J*_μ` and the field is minus half the policy gradient. -/
def pgLoss [Nonempty A] (μ : StateValues S) (hμ : IsProbabilityRow μ) :
    ProjectedLoss (PolicyVec S A) where
  C := policySet S A
  ne := policySet_nonempty
  compact := policySet_compact
  convex := policySet_convex
  Γ := policyProj
  nearest := policyProj_nearest
  J := fun x => M.polCost (tab x) μ - M.optCost μ
  nonneg := fun _ hx => sub_nonneg.mpr (M.optCost_le hx hμ.1)
  continuous := continuous_of_model (F := fun x => M.polCost (tab x) μ - M.optCost μ)
    fun _ hx _ hy => M.pg_model hμ hx hy
  field := fun x => vec (fun s a => -(1/2) * M.polGrad (tab x) μ s a)
  L := M.discount * Fintype.card A * ‖M.cost‖ / (1 - M.discount) ^ 3
  pos := div_nonneg (mul_nonneg (mul_nonneg M.discount_nonneg (Nat.cast_nonneg _))
    (norm_nonneg _)) (pow_nonneg (sub_nonneg.mpr M.discount_lt_one.le) 3)
  model := fun _ hx _ hy => M.pg_model hμ hx hy

lemma pgLoss_stationary [Nonempty A] {μ : StateValues S} (hμ : IsProbabilityRow μ)
    (hpos : ∀ s, 0 < μ s) {x : PolicyVec S A} (hx : (M.pgLoss μ hμ).Stationary x) :
    M.polValue (tab x) = M.optValue := by
  refine M.stationary_optimal hx.1 hμ hpos fun u hu => ?_
  have h := hx.2 (vec u) hu
  change ⟪vec (fun s a => -(1/2) * M.polGrad (tab x) μ s a), vec u - x⟫ ≤ 0 at h
  rw [inner_tab, tab_sub] at h
  simp only [tab_vec, Pi.sub_apply] at h
  have he : ∑ s, ∑ a, -(1/2) * M.polGrad (tab x) μ s a * (u s a - tab x s a) =
      -(1/2) * ∑ s, ∑ a, M.polGrad (tab x) μ s a * (u s a - tab x s a) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  linarith

open Classical in
/-- The value as the occupancy-weighted cost from a point mass. -/
theorem polValue_eq_occupancy {π : S → A → ℝ} (hπ : IsPolicy π) (s₁ : S) :
    M.polValue π s₁ = ∑ s, M.occupancy π (pointRow s₁) s * ∑ a, π s a * M.cost (s, a) := by
  have h := M.performance_difference (π := fun _ _ => 0) hπ (pointRow_prob s₁)
  have h0 : ¬ IsPolicy (fun (_ : S) (_ : A) => (0 : ℝ)) := fun h => by
    have := (h s₁).2; simp at this
  have hv0 : M.polValue (fun _ _ => 0) = 0 := by simp only [polValue, h0, dite_false]
  have hcost (π' : S → A → ℝ) : M.polCost π' (pointRow s₁) = M.polValue π' s₁ := by
    simp [polCost, rowDot, pointRow]
  rw [hcost, hcost, hv0, Pi.zero_apply, sub_zero] at h
  rw [h]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [advantage, polQ, hv0, backup, rowDot]

/-- The normalized occupancy measure is the law of the state at an independent geometric
time with success probability `1 - γ`. -/
theorem occupancy_geometric (π : S → A → ℝ) (ρ : StateValues S) (s : S) :
    (1 - M.discount) * M.occupancy π ρ s =
      ∑' t, (1 - M.discount) * M.discount ^ t * M.stateDist π ρ t s := by
  unfold occupancy
  rw [← tsum_mul_left]
  exact tsum_congr fun t => by ring

/-- The continuation part of the law of an observation `(s₁, s₂, a₂)` after the pair `(s, a)`:
a successor state, then a state drawn from its normalized occupancy measure and an action. -/
def contLaw (π : S → A → ℝ) (s : S) (a : A) (s₁ s₂ : S) (a₂ : A) : ℝ :=
  M.nominal (s, a) s₁ * ((1 - M.discount) * M.occupancy π (pointRow s₁) s₂) * π s₂ a₂

/-- The conditional law of an observation under the policy `π`: a state from the normalized
occupancy measure of `μ`, a uniform action, and the continuation. -/
def pgLaw (μ : StateValues S) (π : S → A → ℝ) (j : S × A × S × S × A) : ℝ :=
  ((1 - M.discount) * M.occupancy π μ j.1 * (1 / Fintype.card A)) *
    M.contLaw π j.1 j.2.1 j.2.2.1 j.2.2.2.1 j.2.2.2.2

/-- The sampled return of an observation: the first cost and the rescaled continuation cost. -/
def pgReturn (j : S × A × S × S × A) : ℝ :=
  M.cost (j.1, j.2.1) + M.discount / (1 - M.discount) * M.cost (j.2.2.2.1, j.2.2.2.2)

open Classical in
/-- The sampled direction: minus an unbiased estimate of the policy gradient. -/
def pgSample (j : S × A × S × S × A) : PolicyVec S A :=
  vec fun s a => if s = j.1 ∧ a = j.2.1 then
    -(Fintype.card A / (1 - M.discount) * M.pgReturn j) else 0

lemma contLaw_nonneg {π : S → A → ℝ} (hπ : IsPolicy π) (s : S) (a : A) (s₁ s₂ : S) (a₂ : A) :
    0 ≤ M.contLaw π s a s₁ s₂ a₂ :=
  mul_nonneg (mul_nonneg ((M.nominal_prob (s, a)).1 s₁)
    (mul_nonneg (sub_nonneg.mpr M.discount_lt_one.le)
      (M.occupancy_nonneg hπ (pointRow_prob s₁) s₂))) ((hπ s₂).1 a₂)

lemma contLaw_sum (π : S → A → ℝ) (s : S) (a : A) (f : S → A → ℝ) :
    ∑ s₁, ∑ s₂, ∑ a₂, M.contLaw π s a s₁ s₂ a₂ * f s₂ a₂ =
      (1 - M.discount) * ∑ s₁, M.nominal (s, a) s₁ *
        ∑ s₂, M.occupancy π (pointRow s₁) s₂ * ∑ a₂, π s₂ a₂ * f s₂ a₂ := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₁ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s₂ _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  simp only [contLaw]; ring

lemma contLaw_mass {π : S → A → ℝ} (hπ : IsPolicy π) (s : S) (a : A) :
    ∑ s₁, ∑ s₂, ∑ a₂, M.contLaw π s a s₁ s₂ a₂ = 1 := by
  have h := M.contLaw_sum π s a (fun _ _ => 1)
  simp only [mul_one] at h
  rw [h]
  have h1 : (1 - M.discount) ≠ 0 := (sub_pos.mpr M.discount_lt_one).ne'
  have hin (s₁ : S) : ∑ s₂, M.occupancy π (pointRow s₁) s₂ * ∑ a₂, π s₂ a₂ =
      1 / (1 - M.discount) := by
    simp only [(hπ _).2, mul_one]; exact M.occupancy_mass hπ (pointRow_prob s₁)
  simp only [hin, ← Finset.sum_mul, (M.nominal_prob (s, a)).2, one_mul]
  field_simp

lemma contLaw_cost {π : S → A → ℝ} (hπ : IsPolicy π) (s : S) (a : A) :
    ∑ s₁, ∑ s₂, ∑ a₂, M.contLaw π s a s₁ s₂ a₂ * M.cost (s₂, a₂) =
      (1 - M.discount) * rowDot (M.nominal (s, a)) (M.polValue π) := by
  rw [M.contLaw_sum π s a (fun s₂ a₂ => M.cost (s₂, a₂))]
  unfold rowDot
  congr 1
  exact Finset.sum_congr rfl fun s₁ _ => by rw [M.polValue_eq_occupancy hπ s₁]

lemma pgLaw_prob [Nonempty A] {π : S → A → ℝ} (hπ : IsPolicy π) {μ : StateValues S}
    (hμ : IsProbabilityRow μ) : IsProbabilityRow (M.pgLaw μ π) := by
  have h1 : (1 - M.discount) ≠ 0 := (sub_pos.mpr M.discount_lt_one).ne'
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun j => mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr M.discount_lt_one.le)
    (M.occupancy_nonneg hπ hμ _)) (by positivity)) (M.contLaw_nonneg hπ _ _ _ _ _), ?_⟩
  simp only [pgLaw, Fintype.sum_prod_type, ← Finset.mul_sum, M.contLaw_mass hπ, mul_one,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
  rw [M.occupancy_mass hπ hμ]
  field_simp

lemma pgReturn_abs_le (j : S × A × S × S × A) :
    |M.pgReturn j| ≤ ‖M.cost‖ / (1 - M.discount) := by
  have h1 : 0 < 1 - M.discount := sub_pos.mpr M.discount_lt_one
  have hc (i : S × A) : |M.cost i| ≤ ‖M.cost‖ := by
    rw [← Real.norm_eq_abs]; exact norm_le_pi_norm M.cost i
  have hk : 0 ≤ M.discount / (1 - M.discount) := div_nonneg M.discount_nonneg h1.le
  unfold pgReturn
  calc _ ≤ |M.cost (j.1, j.2.1)| + M.discount / (1 - M.discount) * |M.cost (j.2.2.2.1, j.2.2.2.2)| := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hk]
    _ ≤ ‖M.cost‖ + M.discount / (1 - M.discount) * ‖M.cost‖ :=
        add_le_add (hc _) (mul_le_mul_of_nonneg_left (hc _) hk)
    _ = ‖M.cost‖ / (1 - M.discount) := by field_simp; ring

open Classical in
lemma pgSample_norm (j : S × A × S × S × A) :
    ‖M.pgSample j‖ ≤ Fintype.card A * ‖M.cost‖ / (1 - M.discount) ^ 2 := by
  have h1 : 0 < 1 - M.discount := sub_pos.mpr M.discount_lt_one
  set w := -(Fintype.card A / (1 - M.discount) * M.pgReturn j) with hw
  have hsq : ‖M.pgSample j‖ ^ 2 = w ^ 2 := by
    rw [norm_sq_tab]
    simp only [pgSample, tab_vec, ite_pow, ite_and, ← hw]
    simp [Finset.sum_ite_eq']
  have hwle : |w| ≤ Fintype.card A * ‖M.cost‖ / (1 - M.discount) ^ 2 := by
    rw [hw, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    calc _ ≤ Fintype.card A / (1 - M.discount) * (‖M.cost‖ / (1 - M.discount)) :=
          mul_le_mul_of_nonneg_left (M.pgReturn_abs_le j) (by positivity)
      _ = _ := by field_simp
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs]
  exact hwle

open Classical in
/-- The sampled direction is unbiased for minus the policy gradient. -/
theorem pgSample_mean [Nonempty A] {π : S → A → ℝ} (hπ : IsPolicy π) (μ : StateValues S) :
    ∑ j, M.pgLaw μ π j • M.pgSample j = vec fun s a => -M.polGrad π μ s a := by
  have h1 : (1 - M.discount) ≠ 0 := (sub_pos.mpr M.discount_lt_one).ne'
  have hA : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ext_tab fun s' a' => ?_
  rw [tab_sum]
  simp only [tab_smul, pgSample, tab_vec, Fintype.sum_prod_type]
  have hout (s : S) (a : A) : ∑ s₁, ∑ s₂, ∑ a₂, M.pgLaw μ π (s, a, s₁, s₂, a₂) *
      (if s' = s ∧ a' = a then -(Fintype.card A / (1 - M.discount) *
        M.pgReturn (s, a, s₁, s₂, a₂)) else 0) =
      if s = s' ∧ a = a' then ∑ s₁, ∑ s₂, ∑ a₂, M.pgLaw μ π (s, a, s₁, s₂, a₂) *
        -(Fintype.card A / (1 - M.discount) * M.pgReturn (s, a, s₁, s₂, a₂)) else 0 := by
    by_cases h : s = s' ∧ a = a'
    · obtain ⟨rfl, rfl⟩ := h; simp
    · have h' : ¬ (s' = s ∧ a' = a) := fun ⟨e1, e2⟩ => h ⟨e1.symm, e2.symm⟩
      simp [h, h']
  simp only [hout]
  simp only [ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  have hsplit : ∑ s₁, ∑ s₂, ∑ a₂, M.pgLaw μ π (s', a', s₁, s₂, a₂) *
      -(Fintype.card A / (1 - M.discount) * M.pgReturn (s', a', s₁, s₂, a₂)) =
      -((1 - M.discount) * M.occupancy π μ s' * (1 / Fintype.card A)) *
        (Fintype.card A / (1 - M.discount)) *
        (M.cost (s', a') * ∑ s₁, ∑ s₂, ∑ a₂, M.contLaw π s' a' s₁ s₂ a₂ +
          M.discount / (1 - M.discount) *
            ∑ s₁, ∑ s₂, ∑ a₂, M.contLaw π s' a' s₁ s₂ a₂ * M.cost (s₂, a₂)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ =>
      Finset.sum_congr rfl fun a₂ _ => ?_
    simp only [pgLaw, pgReturn]; ring
  rw [hsplit, M.contLaw_mass hπ, M.contLaw_cost hπ]
  simp only [polGrad, polQ, backup]
  field_simp

lemma pg_close [Nonempty A] {ρ : StateValues S} (hρ : IsProbabilityRow ρ) {x y : PolicyVec S A}
    (hx : x ∈ policySet S A) (hy : y ∈ policySet S A) :
    |M.polCost (tab x) ρ - M.polCost (tab y) ρ| ≤
      M.discount * Fintype.card A * ‖M.cost‖ / (1 - M.discount) ^ 3 * ‖x - y‖ ^ 2 +
        √(Fintype.card A * ‖M.cost‖ ^ 2 / (1 - M.discount) ^ 4) * ‖x - y‖ := by
  set v : PolicyVec S A := vec (fun s a => -(1/2) * M.polGrad (tab y) ρ s a)
  have hm := M.pg_model hρ hy hx
  have hv : 2 * ‖v‖ ≤ √(Fintype.card A * ‖M.cost‖ ^ 2 / (1 - M.discount) ^ 4) := by
    apply Real.le_sqrt_of_sq_le
    have h4 : (2 * ‖v‖) ^ 2 = ∑ s, ∑ a, M.polGrad (tab y) ρ s a ^ 2 := by
      rw [mul_pow, norm_sq_tab, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [v, tab_vec]; ring
    rw [h4]; exact M.polGrad_sq_le hy hρ
  have hi : |2 * ⟪v, x - y⟫| ≤ √(Fintype.card A * ‖M.cost‖ ^ 2 / (1 - M.discount) ^ 4) *
      ‖x - y‖ := by
    rw [abs_mul, abs_two]
    calc 2 * |⟪v, x - y⟫| ≤ 2 * (‖v‖ * ‖x - y‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ = (2 * ‖v‖) * ‖x - y‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hv (norm_nonneg _)
  have he : M.polCost (tab x) ρ - M.polCost (tab y) ρ =
      ((M.polCost (tab x) ρ - M.optCost ρ) - (M.polCost (tab y) ρ - M.optCost ρ) +
        2 * ⟪v, x - y⟫) - 2 * ⟪v, x - y⟫ := by ring
  rw [he]
  exact (abs_sub _ _).trans (add_le_add hm hi)

open Classical in
/-- **Sampled policy gradient descent.** Projected stochastic policy gradient descent with the
sampled direction and Robbins–Monro steps converges almost surely to the optimal values,
when the start distribution `μ` has full support. The observation is drawn from the law
`pgLaw` of the current policy. -/
theorem sampled_policy_gradient [Nonempty A] [MeasurableSpace S] [MeasurableSingletonClass S]
    [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : StateValues S} (hμ : IsProbabilityRow μ) (hpos : ∀ s, 0 < μ s)
    {a : ℕ → ℝ} (ha : RobbinsMonro a)
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → S × A × S × S × A} {x : ℕ → Ω → PolicyVec S A}
    (hrun : SampleRun X x (fun n y j => policyProj (y + a n • M.pgSample j)))
    (hs : SampleRun.AdaptiveLaw ℙ ℱ (fun _ y => M.pgLaw μ (tab y)) x X)
    (h0 : ∀ ω, IsPolicy (tab (x 0 ω))) :
    ∀ᵐ ω ∂ℙ, Tendsto (fun n => M.polValue (tab (x n ω))) atTop (𝓝 M.optValue) := by
  have hmem : ∀ n ω, x n ω ∈ policySet S A := by
    intro n ω
    cases n with
    | zero => exact h0 ω
    | succ n => rw [hrun.update]; exact (policyProj_nearest _).1
  have happ := (M.pgLoss μ hμ).sampled_approach (G := fun _ j => M.pgSample j) ha
    (B := Fintype.card A * ‖M.cost‖ / (1 - M.discount) ^ 2) hrun hs
    (fun _ y hy => M.pgLaw_prob hy hμ) h0 (fun _ _ j => M.pgSample_norm j) (fun _ y hy => by
      rw [M.pgSample_mean hy μ]
      refine ext_tab fun s a => ?_
      simp only [tab_vec, tab_smul, pgLoss]
      ring)
  filter_upwards [happ] with ω hω
  refine tendsto_pi_nhds.mpr fun s => ?_
  set L := M.discount * Fintype.card A * ‖M.cost‖ / (1 - M.discount) ^ 3
  set K := √(Fintype.card A * ‖M.cost‖ ^ 2 / (1 - M.discount) ^ 4)
  have hL : 0 ≤ L := div_nonneg (mul_nonneg (mul_nonneg M.discount_nonneg (Nat.cast_nonneg _))
    (norm_nonneg _)) (pow_nonneg (sub_nonneg.mpr M.discount_lt_one.le) 3)
  have hK : 0 ≤ K := Real.sqrt_nonneg _
  have hval (y : PolicyVec S A) : M.polCost (tab y) (pointRow s) = M.polValue (tab y) s := by
    simp [polCost, rowDot, pointRow]
  rw [Metric.tendsto_nhds]
  intro ε hε
  set δ := min 1 (ε / (L + K + 1))
  have hδ : 0 < δ := lt_min one_pos (div_pos hε (by linarith))
  filter_upwards [hω δ hδ] with n hn
  obtain ⟨y, hy, hny⟩ := hn
  have h := M.pg_close (pointRow_prob s) (hmem n ω) hy.1
  have hy0 : M.polValue (tab y) = M.optValue := M.pgLoss_stationary hμ hpos hy
  rw [hval, hval, hy0] at h
  rw [Real.dist_eq]
  set d := ‖x n ω - y‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hd1 : d ≤ 1 := hny.le.trans (min_le_left _ _)
  have hd2 : d < ε / (L + K + 1) := hny.trans_le (min_le_right _ _)
  have hlt : (L + K + 1) * d < ε := by
    rwa [lt_div_iff₀ (by linarith), mul_comm] at hd2
  calc |M.polValue (tab (x n ω)) s - M.optValue s| ≤ L * d ^ 2 + K * d := h
    _ ≤ L * d + K * d := by nlinarith [mul_le_mul_of_nonneg_left hd1 (mul_nonneg hL hd0)]
    _ ≤ (L + K + 1) * d := by nlinarith
    _ < ε := hlt

end MDP
end
end Lemmata.RL
