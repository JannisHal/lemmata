module

public import Lemmata.BoundedIndependence.LPPCP.Fourier
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! A slightly non-sharp real Bonami inequality. Only exponents near two are needed.
We use the tangent bound `(1+s)^a ≤ 1+a*s` for `0 ≤ a ≤ 1`, not differentiation. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP

lemma Law.minkowski {X : Type} [Fintype X] (μ : Law X) {p A B : ℝ} (hp : 1 ≤ p)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (f g : X → ℝ) (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i)
    (h₁ : μ.avg (fun x => f x ^ p) ≤ A ^ p) (h₂ : μ.avg (fun x => g x ^ p) ≤ B ^ p) :
    μ.avg (fun x => (f x + g x) ^ p) ≤ (A + B) ^ p := by
  have hp' : 0 < p := by linarith
  let w (i : X) := μ.w i ^ p⁻¹
  have hw (i : X) : 0 ≤ w i := Real.rpow_nonneg (μ.nonneg i) _
  have he (f : X → ℝ) (hf : ∀ i, 0 ≤ f i) :
      (∑ i, (w i * f i) ^ p) = μ.avg (fun x => f x ^ p) := by
    apply sum_congr rfl
    intro i _
    rw [Real.mul_rpow (hw i) (hf i), show w i ^ p = μ.w i from
        Real.rpow_inv_rpow (μ.nonneg i) hp'.ne']
  have h := Real.Lp_add_le_of_nonneg univ (f := fun i => w i * f i) (g := fun i => w i * g i)
    hp (fun i _ => mul_nonneg (hw i) (hf i)) (fun i _ => mul_nonneg (hw i) (hg i))
  simp only [← mul_add, one_div] at h
  rw [he (fun i => f i + g i) (fun i => add_nonneg (hf i) (hg i)), he f hf, he g hg] at h
  have h₃ := h.trans (add_le_add (Real.rpow_le_rpow (μ.pos fun i => Real.rpow_nonneg (hf i) _) h₁
    (inv_nonneg.mpr hp'.le)) (Real.rpow_le_rpow (μ.pos fun i => Real.rpow_nonneg (hg i) _) h₂
    (inv_nonneg.mpr hp'.le)))
  rw [Real.rpow_rpow_inv hA hp'.ne', Real.rpow_rpow_inv hB hp'.ne'] at h₃
  have hn := μ.pos (f := fun i => (f i + g i) ^ p)
    fun i => Real.rpow_nonneg (add_nonneg (hf i) (hg i)) _
  simpa only [Real.rpow_inv_rpow hn hp'.ne'] using
    Real.rpow_le_rpow (Real.rpow_nonneg hn _) h₃ hp'.le

private lemma tangent {a A : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hA : 0 < A) (X : ℝ) (hX : 0 ≤ X) :
    X ^ (a+1) ≤ A ^ a * (X * (1 + a * ((X-A)/A))) := by
  have he : X = A * (1 + (X-A)/A) := by field_simp; ring
  have hn : -1 ≤ (X-A)/A := by rw [le_div_iff₀ hA]; linarith
  rw [Real.rpow_add_one' hX (by linarith), ← mul_assoc, mul_right_comm (A ^ a) X]
  apply mul_le_mul_of_nonneg_right _ hX
  conv_lhs => rw [he]
  rw [Real.mul_rpow hA.le (by linarith)]
  exact mul_le_mul_of_nonneg_left (rpow_one_add_le_one_add_mul_self hn ha ha') (by positivity)

lemma two_point {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (u v : ℝ) :
    ((u+v)^2)^(a+1) + ((u-v)^2)^(a+1) ≤ 2 * (u^2 + (1+4*a)*v^2)^(a+1) := by
  let A := u^2 + v^2
  let B := u^2 + (1+4*a)*v^2
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : A ≤ B := by unfold A B; nlinarith [mul_nonneg ha (sq_nonneg v)]
  rcases hA.eq_or_lt with he|hp
  · unfold A at he
    have hu : u = 0 := by nlinarith [sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u]
    simp [hu, hv, two_mul]
  calc
    _ ≤ A^a * ((u+v)^2 * (1 + a * (((u+v)^2-A)/A))) +
        A^a * ((u-v)^2 * (1 + a * (((u-v)^2-A)/A))) :=
      add_le_add (tangent ha ha' hp _ (sq_nonneg _)) (tangent ha ha' hp _ (sq_nonneg _))
    _ ≤ A^a * (2*B) := by
      rw [← mul_add]
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hp.le _)
      field_simp
      unfold A B
      nlinarith only [mul_nonneg ha (show 0 ≤ v^4 by positivity)]
    _ ≤ B^a * (2*B) := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hp.le hB ha)
      (mul_nonneg (by norm_num) (hp.le.trans hB))
    _ = _ := by change _ = 2 * B^(a+1); rw [Real.rpow_add_one (hp.trans_le hB).ne']; ring

variable {m : ℕ}

private def expansion (A : Mask m) (θ : ℝ) (c : Mask m → ℝ) (x : Cube m) :=
  ∑ S ∈ A.powerset, (θ^S.card * c S) * chi S x

private lemma expansion_flip {i : Fin m} {A : Mask m} (hi : i ∉ A) (θ : ℝ)
    (c : Mask m → ℝ) (x : Cube m) : expansion A θ c (flip i x) = expansion A θ c x := by
  apply sum_congr rfl
  intro S hs
  rw [chi_flip, ite_eq_right (fun h => hi (mem_powerset.mp hs h))]

private lemma expansion_insert {i : Fin m} {A : Mask m} (hi : i ∉ A) (θ : ℝ)
    (c : Mask m → ℝ) (x : Cube m) : expansion (insert i A) θ c x =
      expansion A θ c x + θ * bit (x i) * expansion A θ (fun S => c (insert i S)) x := by
  unfold expansion
  rw [sum_powerset_insert hi, mul_sum]
  congr 1
  apply sum_congr rfl
  intro S hs
  have hn : i ∉ S := fun h => hi (mem_powerset.mp hs h)
  rw [card_insert_of_notMem hn, pow_succ, show chi (insert i S) x = bit (x i) * chi S x from
    prod_insert hn]
  ring

private lemma expansion_bound {a θ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hθ : (1+4*a)*θ^2 ≤ 1)
    (A : Mask m) (c : Mask m → ℝ) :
    (U m).avg (fun x => (expansion A θ c x ^ 2) ^ (a+1)) ≤
      (∑ S ∈ A.powerset, c S ^ 2) ^ (a+1) := by
  induction A using Finset.induction_on generalizing c with
  | empty => simp [expansion]
  | @insert i A hi ih =>
    let c' := fun S : Mask m => c (insert i S)
    let F := expansion A θ c
    let G := expansion A θ c'
    let H := fun x => (expansion (insert i A) θ c x ^ 2) ^ (a+1)
    have hpt (x : Cube m) : H x + H (flip i x) ≤ 2 * (F x ^ 2 + G x ^ 2) ^ (a+1) := by
      have he : bit (flip i x i) = -bit (x i) := by simp [flip]
      simp only [H, expansion_insert hi, expansion_flip hi, he, mul_neg, neg_mul, ← sub_eq_add_neg]
      apply le_trans (two_point ha ha' (F x) (θ * bit (x i) * G x))
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      simp only [mul_pow, bit_sq, mul_one, add_le_add_iff_left]
      nlinarith only [mul_le_mul_of_nonneg_right hθ (sq_nonneg (G x))]
    have h := (U m).mono hpt
    rw [Law.add, U_flip, Law.smul] at h
    rw [sum_powerset_insert hi]
    have hs := (U m).minkowski (p := a+1) (by linarith)
      (sum_nonneg (s := A.powerset) fun S _ => sq_nonneg (c S))
      (sum_nonneg (s := A.powerset) fun S _ => sq_nonneg (c' S))
      (fun x => F x ^ 2) (fun x => G x ^ 2) (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
      (ih c) (ih c')
    exact le_trans (show (U m).avg H ≤ _ from by linarith only [h]) hs

/-- Bonami with `p = 2+2a` and noise at most `(1+4a)^(-1/2)`. -/
theorem hypercontract {k : ℕ} {a θ : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) (hθ : (1+4*a)*θ^2 ≤ 1)
    (c : Mask m → ℝ) (hc : ∑ S ∈ levels m k, c S ^ 2 ≤ 1) :
    (U m).avg (fun x => (series k (fun S => θ^S.card * c S) x ^ 2) ^ (a+1)) ≤ 1 := by
  let b := fun S => if S ∈ levels m k then c S else 0
  have he (x : Cube m) : series k (fun S => θ^S.card * c S) x = expansion univ θ b x := by
    simp [series, expansion, b, levels, sum_filter, mul_ite, ite_mul]
  have hb : ∑ S ∈ (univ : Mask m).powerset, b S ^ 2 ≤ 1 := by
    simpa [b, levels, sum_filter, ite_pow] using hc
  simp_rw [he]
  exact (expansion_bound ha ha' hθ _ b).trans (Real.rpow_le_one
    (sum_nonneg fun _ _ => sq_nonneg _) hb (by positivity))

end LPPCP
