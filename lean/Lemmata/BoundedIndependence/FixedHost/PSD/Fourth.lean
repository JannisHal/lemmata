module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Polar
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

open Fourth
open scoped InnerProductSpace

variable {I R : Type} [DecidableEq I] [Fintype I] [Fintype R]

namespace Bundle

def image (A : Bundle I R) (a : ℝ) (w : Vec R) : Space I (EuclideanSpace ℂ A.J) :=
  output (columns (A.slice w)) (a : ℂ)

omit [Fintype R] in
lemma image_at (A : Bundle I R) (a : ℝ) (w : Vec R) (x : Cube I) (j : A.J) :
    A.image a w x j = (noise a (fun y => A.atX y w j) x : ℂ) :=
  column_value (A.slice w) a x j

omit [Fintype R] in
lemma image_add (A : Bundle I R) (a : ℝ) (v w : Vec R) :
    A.image a (v+w) = A.image a v + A.image a w := by
  ext x j
  simp only [PiLp.add_apply,image_at,map_add,Pi.add_apply,noise_add,
    Complex.ofReal_add]

omit [Fintype R] in
lemma image_power (A : Bundle I R) (t : ℝ) (w : Vec R) :
    power (A.image (rho t) w) = ((A.slice w).smoothed t).mass :=
  column_power _ _

omit [Fintype R] in
lemma image_original (A : Bundle I R) (w : Vec R) :
    power (A.image 1 w) = A.form w := by
  rw [image,Complex.ofReal_one]
  exact original_power (A.slice w)

omit [Fintype R] in
lemma image_small (A : Bundle I R) (w : Vec R) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ‖A.image s w‖ ≤ ‖A.image 1 w‖ := by
  have hz : Lens (s:ℂ) := by
    simp only [Lens,Complex.norm_real,Real.norm_of_nonneg hs.le,Complex.ofReal_im]
    constructor <;> nlinarith [sq_nonneg (1-s^2)]
  rw [image,image,Complex.ofReal_one]
  exact contract _ hz

omit [Fintype R] in
lemma image_approx (A : Bundle I R) (w : Vec R) (d : ℕ) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) :
    ∃ P : Space I (EuclideanSpace ℂ A.J), VectorDegree d P ∧
      ‖A.image s w - P‖ ≤ 2*(1-gain s)^(d+1)*‖A.image 1 w‖ := by
  simp only [image,Complex.ofReal_one]
  exact vector_approx _ _ hs hs'

def product (A : Bundle I R) [DecidableEq R] (s : ℝ) (x : Cube I) : Mat R :=
  innerMatrix fun i => A.image s (basisVec i) x

omit [Fintype R] in
lemma product_polar (A : Bundle I R) [DecidableEq R] (t : ℝ) (x : Cube I) (i j : R) :
    A.product (rho t) x i j =
      (1/2:ℝ) * ((((A.slice (basisVec i + basisVec j)).smoothed t).mass x) -
        ((A.slice (basisVec i)).smoothed t).mass x -
        ((A.slice (basisVec j)).smoothed t).mass x) := by
  change (⟪A.image (rho t) (basisVec i) x,A.image (rho t) (basisVec j) x⟫_ℂ).re = _
  rw [polar,← image_add,image_power,image_power,image_power]

end Bundle

variable [DecidableEq R]

lemma fourth_matrix (F : Bundle I R) {d D : ℕ} (hd : 2*d ≤ D) {s : ℝ}
    (hs : 0 < s) (hs' : s < 1) {K : ℝ} (hh : ∀ i : R, len (F.form (basisVec i)) ≤ K) :
    ∃ P : Cube I → Mat R, (∀ x, (P x).PosSemidef) ∧
      (∀ i j, Degree D (fun x => P x i j)) ∧
      ∀ i j, len (fun x => F.product s x i j - P x i j) ≤ 24*(1-gain s)^(d+1)*K := by
  choose Q hq he using fun i : R => F.image_approx (basisVec i) d hs hs'
  let P := fun x => innerMatrix fun i => Q i x
  refine ⟨P,fun x => inner_pos _,fun i j => (hq i).cross (hq j) hd,fun i j => ?_⟩
  let t := (1-gain s)^(d+1)
  have ha := (sub_pos.mpr (gain_lt hs hs')).le
  have ht : 0 ≤ t := pow_nonneg ha _
  have ht' : t ≤ 1 := pow_le_one₀ ha (by linarith [gain_pos hs hs'])
  let H := fun i : R => F.image 1 (basisVec i)
  obtain ⟨k,hk,hk'⟩ : ∃ k, ‖H i‖ ≤ ‖H k‖ ∧ ‖H j‖ ≤ ‖H k‖ := by
    rcases le_total ‖H i‖ ‖H j‖ with h|h
    · exact ⟨j,h,le_rfl⟩
    · exact ⟨i,le_rfl,h⟩
  have hm : 0 ≤ 2*t := by positivity
  have hu : len (power (H k)) ≤ K := by unfold H; rw [Bundle.image_original]; exact hh k
  exact (cross_error _ _ _ _ _ ht ht' ((F.image_small _ hs hs').trans hk)
    ((F.image_small _ hs hs').trans hk') ((he i).trans (mul_le_mul_of_nonneg_left hk hm))
    ((he j).trans (mul_le_mul_of_nonneg_left hk' hm))).trans
      (mul_le_mul_of_nonneg_left hu (by positivity))

end FixedHost.Rank.PSD
