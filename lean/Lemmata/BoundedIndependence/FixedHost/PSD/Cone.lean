module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Rank
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

/-! For a singular system the order is tested on the range of the
square root of the total matrix. This cone contains all positive
semidefinite matrices, and also the skew-symmetric subspace. -/

variable {R : Type} [Fintype R]

lemma quad_smul (t : ℝ) (M : Mat R) (v : Vec R) :
    quad (t • M) v = t * quad M v := by
  simp only [quad,smul_mulVec,dotProduct_smul,smul_eq_mul]

lemma quad_conjugate (A M : Mat R) (v : Vec R) :
    quad (Aᵀ*M*A) v = quad M (A *ᵥ v) := by
  rw [quad,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,
    ← mulVec_transpose,transpose_transpose]
  rfl

def onRange (B : Mat R) : PointedCone ℝ (Mat R) where
  carrier := {M | ∀ w, 0 ≤ quad M (B *ᵥ w)}
  add_mem' := by
    intro M N hm hn w
    rw [quad_add]
    exact add_nonneg (hm w) (hn w)
  zero_mem' := by
    intro w
    simp [quad]
  smul_mem' := by
    intro t M hm w
    change 0 ≤ quad ((t:ℝ) • M) _
    rw [quad_smul]
    exact mul_nonneg t.prop (hm w)

lemma cone_mem {B M : Mat R} (h : M.PosSemidef) : M ∈ onRange B :=
  fun _ => quad_nn h _

variable [DecidableEq R]

lemma quad_single (i j : R) (v : Vec R) :
    quad (Matrix.single i j 1) v = v i * v j := by
  simp [quad,single_mulVec_eq,dotProduct_smul,mul_comm]

lemma skew (B : Mat R) (i j : R) :
    Matrix.single i j 1 - Matrix.single j i 1 ∈ onRange B := by
  intro w
  rw [quad_sub,quad_single,quad_single,mul_comm,sub_self]

lemma represent (g : Mat R →ₗ[ℝ] ℝ) (M : Mat R) :
    g M = pair (Matrix.of fun i j => g (Matrix.single i j 1)) M := by
  let T := Matrix.of fun i j => g (Matrix.single i j 1)
  have he (i j : R) (c : ℝ) : g (Matrix.single i j c) = T i j * c := by
    have hh : Matrix.single i j c = c • (Matrix.single i j 1 : Mat R) := by
      ext k l
      simp [single_apply]
    rw [hh,map_smul,smul_eq_mul,mul_comm]
    rfl
  calc
    _ = g (∑ i, ∑ j, Matrix.single i j (M i j)) := congrArg g (matrix_eq_sum_single M)
    _ = _ := by simp only [map_sum,he,mul_one]; rfl

lemma cone_dual (B : Mat R) (g : Mat R →ₗ[ℝ] ℝ) (h : ∀ M ∈ onRange B, 0 ≤ g M) :
    ∃ T : Mat R, T.PosSemidef ∧ ∀ M, g M = pair T M := by
  let T := Matrix.of fun i j => g (Matrix.single i j 1)
  refine ⟨T,psd_intro (IsHermitian.ext fun i j => ?_) (fun v => ?_),represent g⟩
  · have h1 := h _ (skew B i j)
    have h2 := h _ (skew B j i)
    rw [map_sub] at h1 h2
    rw [star_trivial]
    exact (sub_nonneg.mp h1).antisymm (sub_nonneg.mp h2)
  · have hh := posSemidef_vecMulVec_self_star v
    rw [star_trivial] at hh
    have hx := h _ (cone_mem hh)
    rwa [represent g,pair_outer] at hx

/-- B factors linearly through its square. The factor only needs to
be defined on the image of the square and can then be extended. -/
lemma factor_root {B : Mat R} (hb : B.IsHermitian) :
    ∃ V : Mat R, V * (B*B) = B := by
  let S := B * B
  have hs : Function.Surjective S.mulVecLin.rangeRestrict := by
    rintro ⟨_,u,rfl⟩
    exact ⟨u,rfl⟩
  have hk : LinearMap.ker S.mulVecLin.rangeRestrict ≤ LinearMap.ker B.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hz : (B*B) *ᵥ v = 0 := congrArg Subtype.val hv
    have hh : norm2 (B *ᵥ v) = 0 := by rw [← quad_sq hb,quad,hz,dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hh
  let f := LinearMap.liftOfSurjective hs ⟨B.mulVecLin,hk⟩
  obtain ⟨g,hg⟩ := f.exists_extend
  refine ⟨LinearMap.toMatrix' g,Matrix.mulVec_injective ?_⟩
  funext v
  rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec]
  have hh := DFunLike.congr_fun hg (S.mulVecLin.rangeRestrict v)
  exact hh.trans (LinearMap.equivOfSurjective_apply hs hk)

lemma spans {B : Mat R} (hb : B.IsHermitian) (M : Mat R) :
    ∃ c : ℝ, c • (B*B) + M ∈ onRange B := by
  obtain ⟨V,hv⟩ := factor_root hb
  let T := Vᵀ*M*V
  refine ⟨√(pair T T),fun w => ?_⟩
  have hh := quad_pair T ((B*B) *ᵥ w)
  rw [show quad T _ = _ from quad_conjugate V M _,mulVec_mulVec,hv] at hh
  rw [quad_add,quad_smul,quad_sq hb,mulVec_mulVec]
  linarith [neg_le_abs (quad M (B *ᵥ w))]

lemma full_test {B T : Mat R} (hb : B.IsHermitian)
    (ht : T.IsHermitian) (hk : ∀ v, B *ᵥ v = 0 → T *ᵥ v = 0) (h : T ∈ onRange B) :
    T.PosSemidef := by
  obtain ⟨V,hv⟩ := factor_root hb
  have hv' : (B*B)*Vᵀ = B := by
    have hh := congrArg Matrix.transpose hv
    rwa [transpose_mul,transpose_mul,sym hb] at hh
  apply psd_intro ht
  intro v
  let w := B *ᵥ (Vᵀ *ᵥ v)
  have he : T *ᵥ (v-w) = 0 := by
    apply hk
    unfold w
    rw [mulVec_sub,mulVec_mulVec,mulVec_mulVec,hv',sub_self]
  rw [mulVec_sub,sub_eq_zero] at he
  have hh : quad T v = quad T w := by
    rw [quad,he,exchange ht,he]
    rfl
  rw [hh]
  exact h _

end FixedHost.Rank.PSD
