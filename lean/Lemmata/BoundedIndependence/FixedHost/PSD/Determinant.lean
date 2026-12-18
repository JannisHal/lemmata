module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Compress
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.Convex.Topology
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

/-! Add a small positive scalar matrix to the generating set of the
convex hull. Maximizing the determinant now works on the original
space even when all right factors share a kernel. -/
open Filter Topology

variable {R : Type} [Fintype R] [DecidableEq R]

lemma derivative_sign (T : Mat R) (h : ∀ t : ℝ, 0 < t → t ≤ 1 → (1+t • T).det ≤ 1) :
    T.trace ≤ 0 := by
  let p := (1 + (Polynomial.X : Polynomial ℝ) • T.map Polynomial.C).det.divX.divX
  have he : Tendsto (fun t => T.trace + p.eval t * t) (𝓝[>] (0:ℝ)) (𝓝 (T.trace + p.eval 0 * 0)) :=
    (tendsto_const_nhds.add ((p.continuous.tendsto 0).mul tendsto_id)).mono_left
      nhdsWithin_le_nhds
  rw [mul_zero,add_zero] at he
  refine le_of_tendsto he ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with t ht
  have hh := h t ht.1 ht.2
  rw [det_one_add_smul] at hh
  change 1 + T.trace * t + p.eval t * t^2 ≤ 1 at hh
  apply le_of_mul_le_mul_right _ ht.1
  linarith

lemma trace_optimal (B H : Mat R) (hd : 0 < (H*H).det)
    (h : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b = 1 →
      (a • (H*H) + b • B).det ≤ (H*H).det) :
    (H⁻¹*B*H⁻¹).trace ≤ Fintype.card R := by
  have hu : IsUnit H.det := by
    rw [isUnit_iff_ne_zero]
    rw [det_mul] at hd
    exact left_ne_zero_of_mul hd.ne'
  let T := H⁻¹*B*H⁻¹ - 1
  have he (t : ℝ) : H*(1+t • T)*H = (1-t) • (H*H) + t • B := by
    have hh : H*(H⁻¹*B*H⁻¹)*H = B := by
      rw [← Matrix.mul_assoc,← Matrix.mul_assoc,mul_nonsing_inv _ hu,one_mul,
        Matrix.mul_assoc,nonsing_inv_mul _ hu,mul_one]
    rw [Matrix.mul_add,mul_one,Matrix.mul_smul,Matrix.add_mul,Matrix.smul_mul]
    unfold T
    rw [Matrix.mul_sub,mul_one,Matrix.sub_mul,hh,smul_sub,sub_smul,one_smul]
    abel
  have hh : T.trace ≤ 0 := by
    refine derivative_sign _ (fun t ht ht' => ?_)
    have hl := h (1-t) t (by linarith) ht.le (by ring)
    rw [← he,det_mul,det_mul,det_mul] at hl
    apply le_of_mul_le_mul_right _ hd
    rw [det_mul]
    linarith
  unfold T at hh
  rw [trace_sub,trace_one] at hh
  linarith

variable {X Y : Type} [Fintype X] [Fintype Y]

structure Factors (M : X → Y → ℝ) (R : Type) [Fintype R] where
  left : X → Mat R
  right : Y → Mat R
  left_pos : ∀ x, (left x).PosSemidef
  right_pos : ∀ y, (right y).PosSemidef
  value : ∀ x y, M x y = pair (left x) (right y)

variable {M : X → Y → ℝ}

omit [DecidableEq R] [Fintype X] in
lemma convex_valid (A : X → Mat R) :
    Convex ℝ {B : Mat R | B.PosSemidef ∧ ∀ x, pair (A x) B ≤ 1} := by
  intro B hB C hC a b ha hb he
  refine ⟨(hB.1.smul ha).add (hC.1.smul hb),fun x => ?_⟩
  rw [pair_comm,pair_add,pair_smul,pair_smul,pair_comm B,pair_comm C]
  linarith [mul_le_mul_of_nonneg_left (hB.2 x) ha,mul_le_mul_of_nonneg_left (hC.2 x) hb]

lemma small_identity (A : X → Mat R) (hA : ∀ x, (A x).PosSemidef) :
    ∃ B : Mat R, 0 < B.det ∧ B.PosSemidef ∧ ∀ x, pair (A x) B ≤ 1 := by
  let K := 1 + ∑ x, (A x).trace
  have hk : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one
    (sum_nonneg fun x _ => (hA x).trace_nonneg)
  refine ⟨K⁻¹ • (1 : Mat R),?_,PosSemidef.one.smul (by positivity),fun x => ?_⟩
  · rw [det_smul,det_one,mul_one]
    positivity
  rw [pair_comm,pair_smul,pair_comm,pair_trace _ isHermitian_one,mul_one,inv_mul_le_iff₀ hk,
    mul_one]
  exact (single_le_sum (f := fun x => (A x).trace) (fun x _ => (hA x).trace_nonneg)
    (mem_univ x)).trans (le_add_of_nonneg_left zero_le_one)

lemma optimum (F : Factors M R) (h : ∀ x y, M x y ≤ 1) :
    ∃ H : Mat R, H.PosSemidef ∧ IsUnit H.det ∧
      (∀ x, (H * F.left x * H).trace ≤ 1) ∧
      ∀ y, (H⁻¹ * F.right y * H⁻¹).trace ≤ Fintype.card R := by
  obtain ⟨B,hB,hp,hb⟩ := small_identity F.left F.left_pos
  let s := insert B (Set.range F.right)
  have hc : IsCompact (convexHull ℝ s) :=
    ((Set.finite_range F.right).insert B).isCompact_convexHull ℝ
  have hb' : B ∈ convexHull ℝ s := subset_convexHull ℝ s (Set.mem_insert _ _)
  have hv : s ⊆ {T : Mat R | T.PosSemidef ∧ ∀ x, pair (F.left x) T ≤ 1} := by
    rintro T (rfl|⟨y,rfl⟩)
    · exact ⟨hp,hb⟩
    exact ⟨F.right_pos y,fun x => (F.value x y).symm.le.trans (h x y)⟩
  have ht : Continuous (fun T : Mat R => T.det) := continuous_id.matrix_det
  obtain ⟨W,hw,hm⟩ := hc.exists_isMaxOn ⟨B,hb'⟩ ht.continuousOn
  obtain ⟨hW,hx⟩ := convexHull_min hv (convex_valid F.left) hw
  have hd : 0 < W.det := hB.trans_le (hm hb')
  obtain ⟨H,hH,he⟩ := has_root hW
  have hd' : 0 < (H*H).det := by rw [he]; exact hd
  refine ⟨H,hH,?_,?_,?_⟩
  · rw [det_mul] at hd'
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul hd'.ne')
  · intro x
    have hh := hx x
    rw [pair_trace _ hW.isHermitian,← he,← Matrix.mul_assoc,Matrix.trace_mul_cycle] at hh
    exact hh
  · intro y
    refine trace_optimal _ _ hd' ?_
    intro a b ha hb he'
    rw [he]
    exact hm ((convex_convexHull ℝ s) hw
      (subset_convexHull ℝ s (Set.mem_insert_of_mem _ (Set.mem_range_self y))) ha hb he')

omit [DecidableEq R] in
lemma transform_pos {A H : Mat R} (ha : A.PosSemidef) (hh : H.PosSemidef) :
    (H*A*H).PosSemidef := by
  have he := ha.mul_mul_conjTranspose_same H
  rwa [hh.isHermitian.eq] at he

lemma transform_pair {A B H : Mat R} (hb : B.PosSemidef) (hh : H.PosSemidef)
    (hu : IsUnit H.det) :
    pair (H*A*H) (H⁻¹*B*H⁻¹) = pair A B := by
  rw [pair_trace _ (transform_pos hb hh.inv).isHermitian,pair_trace _ hb.isHermitian]
  have he : H*A*H*(H⁻¹*B*H⁻¹) = H*(A*B)*H⁻¹ := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc (H*A) H H⁻¹,
      mul_nonsing_inv _ hu,mul_one,Matrix.mul_assoc H A B]
  rw [he,Matrix.trace_mul_cycle,nonsing_inv_mul _ hu,one_mul]

theorem balance [Nonempty X] [Nonempty Y] (F : Factors M R) (h : ∀ x y, M x y ≤ 1) :
    ∃ G : Factors M R, size G.left ≤ 1 ∧ size G.right ≤ Fintype.card R := by
  obtain ⟨H,hH,hu,hl,hr⟩ := optimum F h
  let G : Factors M R := {
    left := fun x => H * F.left x * H
    right := fun y => H⁻¹ * F.right y * H⁻¹
    left_pos := fun x => transform_pos (F.left_pos x) hH
    right_pos := fun y => transform_pos (F.right_pos y) hH.inv
    value := fun x y => (F.value x y).trans (transform_pair (F.right_pos y) hH hu).symm
  }
  exact ⟨G,size_trace G.left_pos hl,size_trace G.right_pos hr⟩

end FixedHost.Rank.PSD
