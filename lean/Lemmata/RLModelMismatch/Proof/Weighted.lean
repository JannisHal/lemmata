module

public import Lemmata.RLModelMismatch.Proof.Policy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Topology.MetricSpace.HausdorffDistance

@[expose] public section

namespace Lemmata.RLModelMismatch

/-- A reference transition kernel and a strictly positive stationary probability law. -/
structure Exploration (S : Type*) [Fintype S] where
  kernel : S → StateValues S
  prob : ∀ i, IsProbabilityRow (kernel i)
  weight : StateValues S
  pos : ∀ i, 0 < weight i
  total : ∑ i, weight i = 1
  stationary : ∀ j, ∑ i, weight i * kernel i j = weight j

namespace Exploration

open Function Filter
open scoped Topology
noncomputable section

variable {S : Type*} [Fintype S] (E : Exploration S)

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

/-- Jensen on each exploration row, followed by stationarity. -/
theorem kernel_abs_nonexpansive (x : StateValues S) :
    E.wNorm (fun i => ∑ j, E.kernel i j * |x j|) ≤ E.wNorm x := by
  rw [← sq_le_sq₀ (E.wNorm_nonneg _) (E.wNorm_nonneg _), E.wNorm_sq, E.wNorm_sq]
  calc
    _ ≤ ∑ i, E.weight i * ∑ j, E.kernel i j * x j ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      apply mul_le_mul_of_nonneg_left _ (E.pos i).le
      have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (f := E.kernel i) (g := fun j => E.kernel i j * x j ^ 2)
        (r := fun j => E.kernel i j * |x j|) (fun j _ => (E.prob i).1 j)
        (fun j _ => mul_nonneg ((E.prob i).1 j) (sq_nonneg _))
        (by intro j _; rw [mul_pow, sq_abs]; exact le_of_eq (by ring))
      simpa only [(E.prob i).2, one_mul] using h
    _ = _ := by
      simp_rw [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_mul, E.stationary]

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

/-- The directed weighted discrepancy of Lemma 4.2, including its normalization. -/
def discrepancy (U V : RowSet S) : ℝ :=
  sSup ((fun y => Metric.infDist (E.scale y) (E.scale '' U.carrier) / E.minWeight) '' V.carrier)

/-- The witness form of a bound on the weighted maximum of nearest-row distances. -/
theorem discrepancy_le_iff (U V : RowSet S) (b : ℝ) :
    E.discrepancy U V ≤ b ↔
    ∀ y ∈ V.carrier, ∃ x ∈ U.carrier, E.wNorm (y - x) / E.minWeight ≤ b := by
  have hc : Continuous E.scale := E.scale.toLinearMap.continuous_of_finiteDimensional
  have hf : Continuous (fun y => Metric.infDist (E.scale y) (E.scale '' U.carrier) / E.minWeight) :=
    ((Metric.continuous_infDist_pt _).comp hc).div_const _
  constructor
  · intro h y hy
    obtain ⟨_, ⟨x, hx, rfl⟩, he⟩ := (U.compact.image hc).exists_infDist_eq_dist
      (U.nonempty.image _) (E.scale y)
    refine ⟨x, hx, ?_⟩
    rw [wNorm, map_sub, ← dist_eq_norm, ← he]
    exact le_trans (le_csSup (V.compact.image hf).bddAbove ⟨y, hy, rfl⟩) h
  · intro h
    apply csSup_le (V.nonempty.image _)
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, hb⟩ := h y hy
    rw [wNorm, map_sub, ← dist_eq_norm] at hb
    exact le_trans (div_le_div_of_nonneg_right
      (Metric.infDist_le_dist_of_mem (show E.scale x ∈ E.scale '' U.carrier from ⟨x, hx, rfl⟩))
      E.minWeight_pos.le) hb

/-- Lemma 4.2, with both signs of the support gap for nested sets. -/
theorem weighted_support_gap (U V : RowSet S) (hUV : U.carrier ⊆ V.carrier)
    {b : ℝ} (hb : E.discrepancy U V ≤ b) (v : StateValues S) :
    0 ≤ V.support v - U.support v ∧ V.support v - U.support v ≤ b * E.wNorm v := by
  obtain ⟨y, hy, heq⟩ := V.exists_support v
  obtain ⟨x, hx, hxy⟩ := (E.discrepancy_le_iff U V b).mp hb y hy
  refine ⟨sub_nonneg.mpr (U.support_mono V hUV v), ?_⟩
  calc
    V.support v - U.support v ≤ rowDot y v - rowDot x v := by
      rw [heq]; exact sub_le_sub_left (U.dot_le_support v hx) _
    _ = rowDot (y - x) v := (rowDot_sub_left ..).symm
    _ ≤ |rowDot (y - x) v| := le_abs_self _
    _ ≤ _ := (E.weighted_pairing _ _).trans (mul_le_mul_of_nonneg_right hxy (E.wNorm_nonneg v))

end
end Exploration
end Lemmata.RLModelMismatch
