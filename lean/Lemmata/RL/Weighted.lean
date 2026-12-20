module

public import Lemmata.RL.Rows
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Adjoint

@[expose] public section

namespace Lemmata.RL
open Function Filter
open scoped RealInnerProductSpace InnerProductSpace Topology Classical
noncomputable section

/-- A full-support reference distribution. It need not be stationary for any supplied kernel. -/
structure Weights (S : Type*) [Fintype S] where
  weight : StateValues S
  pos : ∀ i, 0 < weight i
  total : ∑ i, weight i = 1

namespace Weights
variable {S : Type*} [Fintype S] (E : Weights S)

/-- Square-root coordinates take the weighted geometry to ordinary Euclidean geometry. -/
def scale : StateValues S ≃ₗ[ℝ] EuclideanSpace ℝ S where
  toFun x := WithLp.toLp 2 fun i => Real.sqrt (E.weight i) * x i
  invFun x i := x i / Real.sqrt (E.weight i)
  left_inv x := by
    funext i
    exact mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (E.pos i)).ne'
  right_inv x := by
    ext i
    exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr (E.pos i)).ne'
  map_add' x y := by ext i; simp [mul_add]
  map_smul' a x := by ext i; simp [mul_left_comm]

def wNorm (x : StateValues S) : ℝ := ‖E.scale x‖

lemma wNorm_nonneg (x : StateValues S) : 0 ≤ E.wNorm x := norm_nonneg _

theorem wNorm_sq (x : StateValues S) : E.wNorm x ^ 2 = ∑ i, E.weight i * x i ^ 2 := by
  rw [wNorm, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_congr rfl
  intro i _
  exact (mul_pow (Real.sqrt (E.weight i)) (x i) 2).trans
    (congrArg (· * x i ^ 2) (Real.sq_sqrt (E.pos i).le))

lemma wNorm_add_le (x y : StateValues S) : E.wNorm (x + y) ≤ E.wNorm x + E.wNorm y := by
  simp only [wNorm, map_add]; exact norm_add_le ..

lemma wNorm_smul {a : ℝ} (ha : 0 ≤ a) (x : StateValues S) :
    E.wNorm (a • x) = a * E.wNorm x := by
  simp only [wNorm, map_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha]

lemma wNorm_const {a : ℝ} (ha : 0 ≤ a) : E.wNorm (fun _ => a) = a := by
  apply (sq_eq_sq₀ (E.wNorm_nonneg _) ha).mp
  rw [E.wNorm_sq, ← Finset.sum_mul, E.total, one_mul]

lemma wNorm_mono {x y : StateValues S} (h : ∀ i, |x i| ≤ y i) : E.wNorm x ≤ E.wNorm y := by
  rw [← sq_le_sq₀ (E.wNorm_nonneg _) (E.wNorm_nonneg _), E.wNorm_sq, E.wNorm_sq]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (E.pos i).le
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2

/-- Weighted orthogonal projection onto an arbitrary feature subspace. -/
def project (K : Submodule ℝ (StateValues S)) (x : StateValues S) : StateValues S :=
  E.scale.symm ((K.map E.scale.toLinearMap).starProjection (E.scale x))

lemma project_mem (K : Submodule ℝ (StateValues S)) (x : StateValues S) : E.project K x ∈ K := by
  obtain ⟨y, hy, he⟩ := (K.map E.scale.toLinearMap).starProjection_apply_mem (E.scale x)
  unfold project
  rw [← he]
  simpa using hy

theorem project_nonexpansive (K : Submodule ℝ (StateValues S)) (x y : StateValues S) :
    E.wNorm (E.project K x - E.project K y) ≤ E.wNorm (x - y) := by
  simp only [wNorm, project, map_sub, LinearEquiv.apply_symm_apply]
  rw [← map_sub]
  exact Submodule.norm_starProjection_apply_le _ _

/-- The gap between projecting the target and projecting the residual is exactly the
squared norm of the component of the current value outside the tangent space. -/
theorem projection_loss_split (K : Submodule ℝ (StateValues S)) (v t : StateValues S) :
    E.wNorm (v - E.project K t) ^ 2 =
      E.wNorm (E.project K (t - v)) ^ 2 + E.wNorm (v - E.project K v) ^ 2 := by
  let L := K.map E.scale.toLinearMap
  let a := E.scale v - L.starProjection (E.scale t)
  have he : L.starProjection a = -L.starProjection (E.scale t - E.scale v) := by
    unfold a
    rw [map_sub, (L.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem _)),
      map_sub, neg_sub]
  have he' : a - L.starProjection a = E.scale v - L.starProjection (E.scale v) := by
    rw [he, map_sub]; unfold a; abel
  have h := Submodule.norm_sq_eq_add_norm_sq_starProjection a L
  rw [Submodule.starProjection_orthogonal_val, he', he, norm_neg] at h
  simp only [wNorm, project, map_sub, LinearEquiv.apply_symm_apply]
  simpa only [map_sub] using h

lemma scale_inner (x y : StateValues S) :
    ⟪E.scale x, E.scale y⟫ = ∑ i, E.weight i * (x i * y i) := by
  rw [PiLp.inner_apply]
  apply Finset.sum_congr rfl
  intro i _
  change ⟪Real.sqrt (E.weight i) * x i, Real.sqrt (E.weight i) * y i⟫ = _
  change Real.sqrt (E.weight i) * y i * (Real.sqrt (E.weight i) * x i) = _
  linear_combination x i * y i * Real.sq_sqrt (E.pos i).le

/-- Contraction in weighted coordinates gives a unique fixed point and convergence
in the original finite-dimensional topology, not merely in a formal seminorm. -/
theorem weighted_iteration (F : StateValues S → StateValues S) {k : ℝ}
    (hk : 0 ≤ k) (hk₁ : k < 1)
    (hl : ∀ v w, E.wNorm (F v - F w) ≤ k * E.wNorm (v - w)) :
    ∃ v, IsFixedPt F v ∧ (∀ w, IsFixedPt F w → w = v) ∧
      ∀ x, Tendsto (fun n => F^[n] x) atTop (𝓝 v) := by
  let G := fun x => E.scale (F (E.scale.symm x))
  have hg : ContractingWith (⟨k, hk⟩ : NNReal) G := by
    refine ⟨hk₁, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    change ‖E.scale _ - E.scale _‖ ≤ k * ‖x - y‖
    simpa only [wNorm, map_sub, LinearEquiv.apply_symm_apply] using hl (E.scale.symm x) (E.scale.symm y)
  let z := hg.fixedPoint G
  have hz : G z = z := hg.fixedPoint_isFixedPt
  refine ⟨E.scale.symm z, ?_, ?_, ?_⟩
  · apply E.scale.injective
    rw [LinearEquiv.apply_symm_apply]
    exact hz
  · intro w hw
    have hw' : IsFixedPt G (E.scale w) := by
      simp only [IsFixedPt, G, LinearEquiv.symm_apply_apply, hw.eq]
    rw [← show E.scale w = z from hg.fixedPoint_unique hw', LinearEquiv.symm_apply_apply]
  · intro x
    have hc : Continuous E.scale.symm := E.scale.symm.toLinearMap.continuous_of_finiteDimensional
    have ht := (hc.tendsto z).comp (hg.tendsto_iterate_fixedPoint (E.scale x))
    have he : ∀ n : ℕ, E.scale.symm (G^[n] (E.scale x)) = F^[n] x := by
      intro n
      induction n with
      | zero => exact E.scale.symm_apply_apply _
      | succ n ih =>
        rw [iterate_succ_apply', iterate_succ_apply', ← ih]
        exact E.scale.symm_apply_apply _
    simpa only [Function.comp_def, he] using ht

variable (K : Submodule ℝ (StateValues S))

def projector : StateValues S →ₗ[ℝ] StateValues S where
  toFun := E.project K
  map_add' := by intros; simp only [project, map_add]
  map_smul' := by intros; simp only [project, map_smul, RingHom.id_apply]

lemma projector_fixed {x : StateValues S} (hx : x ∈ K) : E.projector K x = x := by
  have hy : E.scale x ∈ K.map E.scale.toLinearMap := ⟨x,hx,rfl⟩
  change E.scale.symm ((K.map E.scale.toLinearMap).starProjection (E.scale x)) = _
  rw [Submodule.starProjection_eq_self_iff.mpr hy, LinearEquiv.symm_apply_apply]

def impulse (i : S) : StateValues S := fun s => if i = s then (E.weight i)⁻¹ else 0

/-- The projected impulse represents evaluation in the feature space. -/
theorem projected_impulse (i : S) : E.project K (E.impulse i) ∈ K ∧
    ∀ x ∈ K, ⟪E.scale (E.project K (E.impulse i)), E.scale x⟫ = x i := by
  refine ⟨E.project_mem _ _, fun x hx => ?_⟩
  have he := (K.map E.scale.toLinearMap).starProjection_inner_eq_zero
    (E.scale (E.impulse i)) (E.scale x) ⟨x,hx,rfl⟩
  rw [inner_sub_left, sub_eq_zero] at he
  rw [project, LinearEquiv.apply_symm_apply, ← he, E.scale_inner]
  simp [impulse, ite_mul, mul_ite, ← mul_assoc, (E.pos i).ne']

variable [Nonempty S]

def minWeight : ℝ := Finset.univ.inf' Finset.univ_nonempty E.weight

lemma minWeight_pos : 0 < E.minWeight :=
  (Finset.lt_inf'_iff _).mpr fun i _ => E.pos i

/-- Weighted pairing for signed row differences; no sign condition on either vector. -/
theorem weighted_pairing (u v : StateValues S) :
    |rowDot u v| ≤ E.wNorm u / E.minWeight * E.wNorm v := by
  rw [div_mul_eq_mul_div, le_div_iff₀ E.minWeight_pos]
  have h : |rowDot u v| * E.minWeight ≤ ∑ i, |E.scale u i| * |E.scale v i| := by
    apply le_trans (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) E.minWeight_pos.le)
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    calc
      |u i * v i| * E.minWeight ≤ |u i * v i| * E.weight i :=
        mul_le_mul_of_nonneg_left (Finset.inf'_le _ (Finset.mem_univ i)) (abs_nonneg _)
      _ = |E.scale u i| * |E.scale v i| := by
        change _ = |Real.sqrt (E.weight i) * u i| * |Real.sqrt (E.weight i) * v i|
        rw [← abs_mul, mul_mul_mul_comm, ← sq, Real.sq_sqrt (E.pos i).le, abs_mul (E.weight i),
          abs_of_pos (E.pos i), mul_comm]
  apply h.trans
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (E.wNorm_nonneg _) (E.wNorm_nonneg _))).mp
  rw [mul_pow, wNorm, wNorm, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  simpa only [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => |E.scale u i|) (fun i => |E.scale v i|)

end Weights

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {S : Type*} [Fintype S] (φ : S → H)

/-- The state values of a linear architecture; redundant features are allowed. -/
def features : H →ₗ[ℝ] StateValues S where
  toFun θ i := ⟪φ i, θ⟫
  map_add' _ _ := by funext i; exact inner_add_right ..
  map_smul' _ _ := by funext i; exact real_inner_smul_right ..

namespace Weights
variable (E : Weights S)

def design := E.scale.toLinearMap.comp (features φ)

def pull := (LinearMap.adjoint (E.design φ)).comp E.scale.toLinearMap

lemma pull_inner (x : StateValues S) (θ : H) :
    ⟪E.pull φ x, θ⟫ = ⟪E.scale x, E.scale (features φ θ)⟫ :=
  LinearMap.adjoint_inner_left (E.design φ) θ (E.scale x)

/-- On the observable subspace every linear architecture is bounded below. -/
lemma design_lower : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ (features φ).kerᗮ, ‖x‖ ≤ c * ‖E.design φ x‖ := by
  let U := (features φ).kerᗮ
  let B := (E.design φ).domRestrict U
  have hi : Injective B := by
    intro x y he
    apply Subtype.ext
    apply sub_eq_zero.mp
    apply Submodule.disjoint_def.mp (features φ).ker.orthogonal_disjoint _ _ (U.sub_mem x.property y.property)
    rw [LinearMap.mem_ker, map_sub, sub_eq_zero]
    exact E.scale.injective he
  obtain ⟨c,hc,h⟩ := B.injective_iff_antilipschitz.mp hi
  refine ⟨c, hc, fun x hx => ?_⟩
  have he := h.le_mul_dist ⟨x,hx⟩ 0
  rw [map_zero, dist_zero_right, dist_zero_right] at he
  exact he

end Weights

omit [Fintype S] in
/-- Orthogonal selection of the parameter representing a specified value. -/
theorem closest_features (θ₀ : H) (u : StateValues S) (hu : u ∈ (features φ).range) :
    ∃ v, features φ v = u ∧ θ₀ - v ∈ (features φ).kerᗮ ∧
      ∀ w, features φ w = u → ‖θ₀-w‖ ^ 2 = ‖θ₀-v‖ ^ 2 + ‖v-w‖ ^ 2 := by
  obtain ⟨z,rfl⟩ := hu
  let K := (features φ).ker
  let v := z + K.starProjection (θ₀-z)
  have hv : features φ v = features φ z := by
    unfold v
    rw [map_add, LinearMap.mem_ker.mp (K.starProjection_apply_mem _), add_zero]
  have hm : θ₀-v ∈ Kᗮ := by
    unfold v; rw [← sub_sub]; exact Submodule.sub_starProjection_mem_orthogonal _
  refine ⟨v,hv,hm,fun w hw => ?_⟩
  have he : v-w ∈ K := LinearMap.mem_ker.mpr (by rw [map_sub, hv, hw, sub_self])
  have ho := (K.mem_orthogonal' _).mp hm _ he
  have h := norm_add_sq_real (θ₀-v) (v-w)
  rwa [ho, mul_zero, add_zero, sub_add_sub_cancel] at h

end
end Lemmata.RL
