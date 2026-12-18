module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Iteration
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

/-! Recover all mixed entries by polarization. The inner products
are taken in a single Hilbert space, so the resulting matrix is positive. -/
open scoped InnerProductSpace
open Fourth

variable {I R E : Type} [DecidableEq I] [Fintype I] [Fintype R]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

def basisVec [DecidableEq R] (i : R) : Vec R := Pi.single i 1

@[simp] lemma basis_norm [DecidableEq R] (i : R) : norm2 (basisVec i) = 1 := norm2_basis _

lemma matrix_polar [DecidableEq R] {M : Mat R} (h : M.IsHermitian) (i j : R) :
    M i j = (1/2:ℝ) * (quad M (basisVec i + basisVec j) -
      quad M (basisVec i) - quad M (basisVec j)) := by
  have he : M j i = M i j := by simpa using h.apply i j
  simp only [quad,basisVec,mulVec_add,mulVec_single_one,add_dotProduct,dotProduct_add,
    single_dotProduct,one_mul,col_apply,he]
  ring

def innerMatrix (P : R → E) : Mat R :=
  Matrix.of fun i j => (⟪P i,P j⟫_ℂ).re

lemma inner_pos (P : R → E) : (innerMatrix P).PosSemidef := by
  refine psd_intro (IsHermitian.ext fun i j => ?_) (fun w => ?_)
  · simp only [star_trivial,innerMatrix,of_apply]
    exact inner_re_symm (𝕜 := ℂ) _ _
  · let Q := ∑ i, (w i:ℂ) • P i
    have hh : ‖Q‖^2 = (⟪Q,Q⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]
      change ‖Q‖^2 = (((‖Q‖:ℝ):ℂ)^2).re
      rw [← Complex.ofReal_pow,Complex.ofReal_re]
    refine le_trans (sq_nonneg ‖Q‖) (le_of_eq ?_)
    rw [hh]
    unfold Q
    rw [sum_inner]
    simp only [inner_sum,inner_smul_left,inner_smul_right,Complex.conj_ofReal,
      Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,
      quad,mulVec,dotProduct,innerMatrix,of_apply,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [DecidableEq I] [Fintype I] in
lemma polar (P Q : Space I E) (x : Cube I) :
    (⟪P x,Q x⟫_ℂ).re = (1/2:ℝ)*(power (P+Q) x - power P x - power Q x) := by
  rw [power,power,power,PiLp.add_apply,norm_add_sq (𝕜 := ℂ),RCLike.re_to_complex]
  ring

def Degree (d : ℕ) (f : Field I) : Prop := poly d (coeff id f) = f

variable {d D : ℕ} {f g : Field I}

lemma Degree.sub (hf : Degree D f) (hg : Degree D g) :
    Degree D (fun x => f x - g x) := by
  funext x
  have hh (S : Finset I) : coeff id (fun y => f y - g y) S = coeff id f S - coeff id g S := by
    simp only [coeff,dot,sub_mul,expect_sub_distrib]
  simp only [poly,hh,sub_mul,sum_sub_distrib]
  exact congrArg₂ (· - ·) (congrFun hf x) (congrFun hg x)

lemma Degree.scale (hf : Degree D f) (c : ℝ) :
    Degree D (fun x => c*f x) := by
  funext x
  simp only [poly,coeff_mul,mul_assoc,← mul_sum]
  exact congrArg (c * ·) (congrFun hf x)

def VectorDegree (d : ℕ) (P : Space I E) : Prop :=
  ∃ a : ↥(low I d) → E, ∀ x, P x = ∑ S, (chi S.val x:ℂ) • a S

variable {P Q : Space I E}

lemma VectorDegree.add (hp : VectorDegree d P) (hq : VectorDegree d Q) :
    VectorDegree d (P+Q) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  exact ⟨fun i => a i+b i,fun x => by simp [ha,hb,smul_add,sum_add_distrib]⟩

lemma VectorDegree.power (hp : VectorDegree d P) (hd : 2*d ≤ D) : Degree D (power P) := by
  obtain ⟨a,ha⟩ := hp
  exact power_poly a ha D hd

lemma VectorDegree.cross (hp : VectorDegree d P) (hq : VectorDegree d Q) (hd : 2*d ≤ D) :
    Degree D (fun x => (⟪P x,Q x⟫_ℂ).re) := by
  simp only [polar P Q]
  exact ((((hp.add hq).power hd).sub (hp.power hd)).sub (hq.power hd)).scale _

lemma length_sub (f g : Field I) : len (fun x => f x - g x) ≤ len f + len g := by
  have hh : len (fun x => -g x) = len g := by simp [len,square]
  simpa only [hh,sub_eq_add_neg] using len_add f (fun x => -g x)

lemma length_polar (f g h : Field I) :
    len (fun x => (1/2:ℝ)*(f x - g x - h x)) ≤ (1/2:ℝ)*(len f + len g + len h) := by
  rw [len_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  exact mul_le_mul_of_nonneg_left ((length_sub _ _).trans
    (add_le_add (length_sub _ _) le_rfl)) (by norm_num)

lemma vector_approx [FiniteDimensional ℂ E] (c : Finset I → E) (d : ℕ)
    {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ P : Space I E, VectorDegree d P ∧
      ‖output c (s:ℂ) - P‖ ≤ 2*(1-gain s)^(d+1)*‖output c 1‖ := by
  let v : ↥(low I d) → Space I E := fun i => wave c i.val
  let S := Submodule.span ℂ (Set.range v)
  have hv : ∀ i : Finset I, i.card ≤ d → wave c i ∈ S :=
    fun i hi => Submodule.subset_span (Set.mem_range.mpr ⟨⟨i,(mem_low d i).mpr hi⟩,rfl⟩)
  obtain ⟨P,hP,hE⟩ := approximate (wave c) Finset.card d S hv (norm_nonneg (output c 1))
    (fun z hz => contract c hz) hs hs'
  obtain ⟨r,hr⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v := v)).mp hP
  refine ⟨P,⟨fun i => r i • c i.val,?_⟩,hE⟩
  intro x
  rw [← hr]
  simp only [v,wave,WithLp.ofLp_sum,Finset.sum_apply,PiLp.smul_apply,smul_smul]
  exact sum_congr rfl fun i _ => by rw [mul_comm]

lemma double_error (F G H : Space I E) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hf : ‖F‖ ≤ 2*‖H‖) (h : ‖F-G‖ ≤ 4*t*‖H‖) :
    len (fun x => power F x - power G x) ≤ 32*t * len (power H) := by
  have hg : ‖G‖ ≤ 6 * ‖H‖ := by
    have hh := norm_sub_norm_le G F
    rw [norm_sub_rev G F] at hh
    nlinarith [norm_nonneg H]
  have hs : ‖F+G‖ ≤ 8*‖H‖ := (norm_add_le _ _).trans (by linarith)
  apply len_product _ _ _ (by positivity)
  exact (mul_le_mul h hs (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring))

lemma cross_error (F G P Q H : Space I E) {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hf : ‖F‖ ≤ ‖H‖) (hg : ‖G‖ ≤ ‖H‖)
    (hp : ‖F-P‖ ≤ 2*t*‖H‖) (hq : ‖G-Q‖ ≤ 2*t*‖H‖) :
    len (fun x => (⟪F x,G x⟫_ℂ).re - (⟪P x,Q x⟫_ℂ).re) ≤ 24*t * len (power H) := by
  have ha := relative_error _ _ _ ht ht' hf hp
  have hb := relative_error _ _ _ ht ht' hg hq
  have hc := double_error (F+G) (P+Q) H ht ht'
    ((norm_add_le _ _).trans (by linarith)) (by
      rw [show F+G-(P+Q) = (F-P)+(G-Q) by abel]
      exact (norm_add_le _ _).trans (by linarith))
  have he (x : Cube I) : (⟪F x,G x⟫_ℂ).re - (⟪P x,Q x⟫_ℂ).re =
      (1/2:ℝ) * ((power (F+G) x - power (P+Q) x) - (power F x - power P x) -
        (power G x - power Q x)) := by
    rw [polar,polar]
    ring
  simp only [he]
  refine (length_polar (fun x => power (F+G) x - power (P+Q) x)
    (fun x => power F x - power P x) (fun x => power G x - power Q x)).trans ?_
  linarith

end FixedHost.Rank.PSD
