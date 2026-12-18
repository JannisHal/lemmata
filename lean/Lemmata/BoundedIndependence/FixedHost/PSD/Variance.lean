module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Bundle
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

/-! Control the variance of the positive square root with a single
scalar envelope. The bound has no factor depending on the order. -/

variable {I R : Type} [DecidableEq I] [Fintype I] [Fintype R]

lemma op_square {S : Mat R} (hS : S.PosSemidef) {g : ℝ} (hg : 0 ≤ g)
    (h : ∀ v, quad S v ≤ norm2 v * g) (v : Vec R) :
    norm2 (S *ᵥ v) ≤ norm2 v * g^2 := by
  classical
  rcases hg.eq_or_lt with rfl|hp
  · have hh := h v
    rw [mul_zero] at hh
    rw [(quad_zero hS v).mp (hh.antisymm (quad_nn hS v))]
    simp
  have hh (w) : quad S w ≤ g*quad (1 : Mat R) w := by
    rw [show quad (1 : Mat R) w = norm2 w by rw [quad,one_mulVec]; rfl,mul_comm]
    exact h _
  have he := relative_sq hS hp hh (show (1 : Mat R) *ᵥ (S *ᵥ v) = S *ᵥ v by simp)
  simpa only [quad,one_mulVec,norm2,mul_comm (g^2)] using he

/-- The noncommutative estimate follows from a polynomial in the same
positive matrix, with remainder B(B+6sI)(B−3sI)². -/
lemma polynomial_bound {B : Mat R} (hb : B.PosSemidef) (v : Vec R) (s : ℝ)
    (hs : 0 ≤ s) :
    (27*s^2)*(norm2 (B *ᵥ v) - 2*s*quad B v) ≤ norm2 ((B*B) *ᵥ v) := by
  let w := B *ᵥ v
  let z := B *ᵥ w
  have hh : quad B (w - (3*s) • v) =
      quad B w - 6*s * norm2 w + 9*s^2*quad B v := by
    rw [sub_eq_add_neg,← neg_smul,expand_add hb.isHermitian]
    change quad B w + 2* -(3*s)*norm2 w + _ = _
    ring
  have hp := mul_nonneg (by positivity : 0 ≤ 6*s) (quad_nn hb (w - (3*s) • v))
  rw [hh] at hp
  have hh' : norm2 (z-(3*s) • w) = norm2 z - 6*s*quad B w + 9*s^2*norm2 w := by
    simp only [norm2,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,dotProduct_comm z w]
    change z ⬝ᵥ z - _ - _ = _
    unfold quad
    unfold z
    ring
  have hp' := norm2_nn (z-(3*s) • w)
  rw [hh'] at hp'
  rw [← mulVec_mulVec]
  change 27*s^2*(norm2 w - 2*s*quad B v) ≤ norm2 z
  linarith

lemma heat_sum {J : Type} [Fintype J] (a : ℝ) (f : J → Field I) :
    heat a (fun x => ∑ j, f j x) = fun x => ∑ j, heat a (f j) x :=
  noise_sum _ _ _

lemma drop_zero (B : Cube I → Mat R) (a : ℝ) (v : Vec R) (x : Cube I) (s : ℝ) :
    2*s*heat a (fun y => quad (B y) v) x - norm2 v * s^2 ≤
      (((asBundle B).slice v).cut (rho a) 0).mass x := by
  let w : Vec R := fun j => heat a (fun y => (B y *ᵥ v) j) x
  have he : heat a (fun y => quad (B y) v) x = v ⬝ᵥ w := by
    unfold quad dotProduct
    rw [heat_sum a (fun i y => v i * (B y *ᵥ v) i)]
    simp only [heat_mul,w]
  have hu := norm2_nn (w-s • v)
  simp only [norm2,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm w v] at hu
  rw [cut_zero,he]
  change _ ≤ ∑ j, w j ^ 2
  rw [← norm2_sum]
  unfold norm2
  linarith

def remBound (a : ℝ) (g : Field I) : Field I :=
  fun x => (2/5) * √(heat a (fun y => g y^2) x)

lemma remBound_nn (a : ℝ) (g : Field I) (x : Cube I) : 0 ≤ remBound a g x := by
  unfold remBound
  positivity

lemma remBound_len {a : ℝ} (ha : 0 ≤ a) (g : Field I) :
    len (remBound a g) = (2/5) * len g := by
  unfold remBound
  rw [len_mul (by norm_num : (0:ℝ) ≤ 2/5)]
  congr 1
  unfold len square
  have hh (i : Cube I) := Real.sq_sqrt (heat_nn ha (fun y => sq_nonneg (g y)) i)
  simp only [hh]
  rw [heat,mean_noise]

lemma variance {a : ℝ} (ha : 0 ≤ a) {g : Field I} (hg : ∀ x, 0 ≤ g x)
    {B : Cube I → Mat R} (hb : ∀ x, (B x).PosSemidef)
    (h : Dominates (asBundle B).form g) :
    Dominates ((asBundle B).tail (rho a) 0) (remBound a g) := by
  intro v x
  let V := heat a (fun y => g y^2) x
  have hv : 0 ≤ V := heat_nn ha (fun _ => sq_nonneg _) x
  let s := √(√V/5)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hs' : s^2 = √V/5 := Real.sq_sqrt (by positivity)
  have he : V = 25 * (s^2)^2 := by rw [hs']; nlinarith [Real.sq_sqrt hv]
  let F := (asBundle B).slice v
  have hh (y : Cube I) :
      27*s^2 * (F.mass y - 2*s*quad (B y) v) ≤ norm2 v * g y^2 := by
    have hu (w) : quad (B y * B y) w = (asBundle B).form w y := by
      rw [quad_sq (hb y).isHermitian,Bundle.form_eq]
      rfl
    have hpos : (B y*B y).PosSemidef := by
      simpa only [sym (hb y).isHermitian] using (gram (B y)).1
    have hx := op_square hpos (hg y) (fun w => (hu w).le.trans (h w y)) v
    rw [show F.mass y = norm2 (B y *ᵥ v) from (asBundle B).form_eq v y]
    exact (polynomial_bound (hb y) v s hs).trans hx
  have hl := heat_mono ha hh x
  simp only [heat_mul,heat_sub] at hl
  change _ ≤ norm2 v * V at hl
  let c := (F.cut (rho a) 0).mass x
  have hc : 2*s*heat a (fun y => quad (B y) v) x - norm2 v*s^2 ≤ c :=
    drop_zero B a v x s
  change heat a F.mass x - c ≤ norm2 v * ((2/5) * √V)
  have hk : (2/5) * √V = 2*s^2 := by linarith
  rw [hk]
  rcases (sq_nonneg s).eq_or_lt with hz|hp
  · have hh' : heat a F.mass x ≤ norm2 v * heat a g x := h.later ha v x
    have hu : heat a g x ^ 2 ≤ V := sq_noise (rho_sq ha) _ _
    have hz' : heat a g x = 0 := by rw [← hz] at he; nlinarith
    rw [hz'] at hh'
    rw [← hz]
    have hc' : 0 ≤ c := Frame.mass_nn _ _
    linarith
  · apply le_of_mul_le_mul_left _ hp
    rw [he] at hl
    have h₀ := mul_nonneg (norm2_nn v) (sq_nonneg (s^2))
    linarith only [hl,mul_le_mul_of_nonneg_left hc hp.le,h₀]

end FixedHost.Rank.PSD
