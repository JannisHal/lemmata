module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Linked
public import Mathlib.Analysis.Matrix.Order
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

/-! We work over the reals. All inequalities are checked against
arbitrary directions, including at singular matrices. -/

abbrev Vec (R : Type) := R → ℝ
abbrev Mat (R : Type) := Matrix R R ℝ

variable {R J : Type} [Fintype R] [Fintype J]

def norm2 (v : Vec R) := v ⬝ᵥ v
def quad (S : Mat R) (v : Vec R) := v ⬝ᵥ (S *ᵥ v)

lemma norm2_sum (v : Vec R) : norm2 v = ∑ i, v i ^ 2 := by simp [norm2,dotProduct,sq]
lemma norm2_nn (v : Vec R) : 0 ≤ norm2 v := by
  rw [norm2_sum]
  exact sum_nonneg fun _ _ => sq_nonneg _

@[simp] lemma norm2_zero : norm2 (0 : Vec R) = 0 := by simp [norm2]
lemma norm2_smul (t : ℝ) (v : Vec R) : norm2 (t • v) = t^2 * norm2 v := by
  simp only [norm2,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

lemma norm2_add (v w : Vec R) :
    norm2 (v+w) ≤ 2*norm2 v + 2*norm2 w := by
  have hh := norm2_nn (v-w)
  simp only [norm2,sub_dotProduct,dotProduct_sub,add_dotProduct,dotProduct_add] at hh ⊢
  linarith

lemma norm2_pair (v : Vec J) (w : Vec R) :
    norm2 (Sum.elim v w) = norm2 v + norm2 w := by
  simp [norm2_sum,Fintype.sum_sum_type]

lemma norm2_basis [DecidableEq R] (i : R) : norm2 (Pi.single i 1) = 1 := by
  simp [norm2]

variable {S T : Mat R}

omit [Fintype R] in
lemma sym (h : S.IsHermitian) : Sᵀ = S := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using h.eq

lemma exchange (h : S.IsHermitian) (v w : Vec R) :
    v ⬝ᵥ (S *ᵥ w) = w ⬝ᵥ (S *ᵥ v) := by
  rw [dotProduct_mulVec,← mulVec_transpose,sym h,dotProduct_comm]

lemma quad_nn (h : S.PosSemidef) (v : Vec R) : 0 ≤ quad S v := by
  simpa only [quad,star_trivial] using h.dotProduct_mulVec_nonneg v

lemma quad_zero (h : S.PosSemidef) (v : Vec R) : quad S v = 0 ↔ S *ᵥ v = 0 := by
  simpa only [quad,star_trivial] using h.dotProduct_mulVec_zero_iff (x := v)

lemma quad_sub (S T : Mat R) (v : Vec R) :
    quad (S-T) v = quad S v - quad T v := by simp [quad,sub_mulVec,dotProduct_sub]

lemma quad_add (S T : Mat R) (v : Vec R) :
    quad (S+T) v = quad S v + quad T v := by simp [quad,add_mulVec,dotProduct_add]

lemma quad_shift [DecidableEq R] (S : Mat R) (t : ℝ) (v : Vec R) :
    quad (S+t • (1 : Mat R)) v = quad S v + t*norm2 v := by
  rw [quad_add]
  simp [quad,norm2,smul_mulVec,dotProduct_smul]

lemma quad_sq (h : S.IsHermitian) (v : Vec R) : quad (S*S) v = norm2 (S *ᵥ v) := by
  rw [quad,← mulVec_mulVec,exchange h]
  rfl

lemma psd_intro (h : S.IsHermitian) (hv : ∀ v, 0 ≤ quad S v) : S.PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg h ?_
  intro v
  rw [star_trivial]
  exact hv v

lemma gram (A : Matrix J R ℝ) :
    (Aᵀ * A).PosSemidef ∧ ∀ v, quad (Aᵀ*A) v = norm2 (A *ᵥ v) := by
  constructor
  · rw [← conjTranspose_eq_transpose_of_trivial]
    exact posSemidef_conjTranspose_mul_self _
  · intro v
    rw [quad,← mulVec_mulVec,dotProduct_mulVec,← mulVec_transpose,transpose_transpose]
    rfl

lemma has_root [DecidableEq R] (h : S.PosSemidef) :
    ∃ B : Mat R, B.PosSemidef ∧ B * B = S :=
  ⟨CFC.sqrt S,(CFC.sqrt_nonneg S).posSemidef,CFC.sqrt_mul_sqrt_self S h.nonneg⟩

lemma expand_add (h : S.IsHermitian) (v w : Vec R) (t : ℝ) :
    quad S (v + t • w) = quad S v + 2*t*(v ⬝ᵥ (S *ᵥ w)) + t^2 * quad S w := by
  simp only [quad,mulVec_add,mulVec_smul,add_dotProduct,dotProduct_add,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,exchange h w v]
  ring

lemma expand_sub (h : S.IsHermitian) (v w : Vec R) :
    quad S (v-w) = quad S v - 2*(v ⬝ᵥ (S *ᵥ w)) + quad S w := by
  simpa only [neg_one_smul,← sub_eq_add_neg,neg_mul,one_mul] using
    (show quad S (v+(-1:ℝ) • w) = quad S v - 2*(v ⬝ᵥ (S *ᵥ w)) + quad S w by
      rw [expand_add h]
      ring)

lemma expand_right (h : S.IsHermitian) (v w : Vec R) (t : ℝ) :
    quad S (t • v - w) = t^2 * quad S v - 2*t*(v ⬝ᵥ (S *ᵥ w)) + quad S w := by
  rw [expand_sub h]
  simp only [quad,mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul]
  ring

/-- An inequality of positive forms supplies a solution on the range
even when the target matrix is singular. -/
lemma solve (hS : S.PosSemidef) (hT : T.PosSemidef) {c : ℝ}
    (h : ∀ v, quad T v ≤ c * quad S v) :
    ∃ B : Vec R →ₗ[ℝ] Vec R, ∀ v, S *ᵥ B v = T *ᵥ v := by
  classical
  have hs : Function.Surjective S.mulVecLin.rangeRestrict := by
    rintro ⟨_,u,rfl⟩
    exact ⟨u,rfl⟩
  have hk : LinearMap.ker S.mulVecLin.rangeRestrict ≤ LinearMap.ker T.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker] at hv ⊢
    have hz : S *ᵥ v = 0 := congrArg Subtype.val hv
    apply (quad_zero hT v).mp
    exact (le_trans (h v) (by rw [(quad_zero hS v).mpr hz,mul_zero])).antisymm (quad_nn hT v)
  let f := LinearMap.liftOfSurjective hs ⟨T.mulVecLin,hk⟩
  obtain ⟨g,hg⟩ := f.exists_extend
  have he : LinearMap.toMatrix' g * S = T := by
    apply Matrix.mulVec_injective
    funext v
    rw [← mulVec_mulVec,LinearMap.toMatrix'_mulVec]
    have hh := DFunLike.congr_fun hg (S.mulVecLin.rangeRestrict v)
    exact hh.trans (LinearMap.equivOfSurjective_apply hs hk)
  have he' := congrArg Matrix.transpose he
  rw [transpose_mul,sym hS.isHermitian,sym hT.isHermitian] at he'
  exact ⟨(LinearMap.toMatrix' g)ᵀ.mulVecLin,fun v => by rw [mulVecLin_apply,mulVec_mulVec,he']⟩

lemma relative (hT : T.PosSemidef) {c : ℝ} (hc : 0 < c)
    (h : ∀ v, quad T v ≤ c * quad S v) {v w : Vec R} (he : S *ᵥ w = T *ᵥ v) :
    quad S w ≤ c * quad T v := by
  have hx : v ⬝ᵥ (T *ᵥ w) = quad S w := by
    rw [exchange hT.isHermitian,quad,he]
  have hu := quad_nn hT (c • v - w)
  rw [expand_right hT.isHermitian,hx] at hu
  apply le_of_mul_le_mul_left _ hc
  linarith [h w]

lemma relative_sq (hT : T.PosSemidef) {c : ℝ} (hc : 0 < c)
    (h : ∀ v, quad T v ≤ c * quad S v) {v w : Vec R} (he : S *ᵥ w = T *ᵥ v) :
    quad S w ≤ c^2 * quad S v := by
  rw [sq,mul_assoc]
  exact (relative hT hc h he).trans (mul_le_mul_of_nonneg_left (h v) hc.le)

end FixedHost.Rank.PSD
