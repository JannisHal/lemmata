module

public import Lemmata.BoundedIndependence.LPPCP.Parity
public import Lemmata.BoundedIndependence.LPPCP.Noise

/-! Independent draws on a finite space, exponential moment bounds, and the
Bernoulli parity calculation. Real expectations are finite sums throughout. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Real
namespace LPPCP
variable {X : Type} [Fintype X] {m M : ℕ} {p γ δ : ℝ}

def Law.iid (μ : Law X) (M : ℕ) : Law (Fin M → X) where
  w x := ∏ i, μ.w (x i)
  nonneg x := prod_nonneg fun _ _ => μ.nonneg _
  mass := by rw [← Fintype.prod_sum (fun (_ : Fin M) x => μ.w x)]; simp [μ.mass]

lemma Law.iid_product (μ : Law X) (M : ℕ) (f : X → ℝ) :
    (μ.iid M).avg (fun x => ∏ i, f (x i)) = μ.avg f ^ M := by
  unfold Law.avg Law.iid
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : Fin M) x => μ.w x * f x), prod_const, card_univ, Fintype.card_fin]

def penalty (f : X → Bool) (z c : ℝ) (x : Fin M → X) :=
  exp (z*((∑ i, val (f (x i))) - M*c))

private lemma exp_quadratic {z : ℝ} (hz : z ≤ 1/2) : exp z ≤ 1 + (z + 2*z^2) := by
  have hp : 0 < 1-z := by linarith
  have h := add_one_le_exp (-z)
  rw [exp_neg, add_comm, ← sub_eq_add_neg] at h
  apply le_trans (b := (1-z)⁻¹) (by
    simpa using (inv_le_inv₀ (by positivity : 0 < (exp z)⁻¹) hp).mpr h)
  rw [inv_le_iff_one_le_mul₀ hp]
  nlinarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg z)]

lemma penalty_bound (μ : Law X) (f : X → Bool) (M : ℕ) {z c b : ℝ} (hz : z ≤ 1/2)
    (h : z * (μ.avg (fun x => val (f x)) - c) + 2*z^2 * μ.avg (fun x => val (f x)) ≤ b) :
    (μ.iid M).avg (penalty f z c) ≤ exp (M*b) := by
  have he (x : X) : exp (z * val (f x)) ≤ 1 + (z+2*z^2)*val (f x) := by
    cases f x
    · simp [val]
    · simpa [val] using exp_quadratic hz
  have h₁ := μ.mono he
  rw [Law.add, Law.const, Law.smul] at h₁
  have h₂ : μ.avg (fun x => exp (z*val (f x))) ≤ exp (b+z*c) := by
    linarith only [h,h₁,add_one_le_exp (b+z*c)]
  have heq : (penalty f z c : (Fin M → X) → ℝ) =
      fun x => (∏ i, exp (z * val (f (x i)))) * exp (-(z*(M*c))) := by
    funext x; rw [penalty, mul_sub, sub_eq_add_neg, exp_add, mul_sum, exp_sum]
  rw [heq, Law.mul, Law.iid_product μ M (fun x => exp (z * val (f x)))]
  apply le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (μ.pos (fun x => (exp_pos (z*val (f x))).le)) h₂ M) (by positivity))
  rw [← exp_nat_mul, ← exp_add]; exact le_of_eq (by congr 1; ring)

/-- The product distribution on indicator masks, represented on the Boolean cube. -/
def bernoulli (m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1/2) : Law (Cube m) where
  w x := (U m).w x * densityKernel (1-2*p) (zeroWord m) x
  nonneg x := mul_nonneg ((U m).nonneg x) (kernel_pos (by linarith) (by linarith) _ _)
  mass := kernel_mass _ _

lemma bernoulli_chi (hp : 0 ≤ p) (hp' : p ≤ 1/2) (S : Mask m) :
    (bernoulli m hp hp').avg (chi S) = (1-2*p)^S.card := by
  have he (J : Mask m) : hat (chi S) J = if S = J then 1 else 0 :=
    (uniform_full m (S.card+J.card)).orth S J le_rfl
  have h : (bernoulli m hp hp').avg (chi S) = noise (1-2*p) (chi S) (zeroWord m) := by
    rw [noise_avg]; simp only [Law.avg, bernoulli, mul_assoc]
  rw [h]; simp [noise,series,he,mul_ite,chi,zeroWord,bit]

lemma bernoulli_bit (hp : 0 ≤ p) (hp' : p ≤ 1/2) (i : Fin m) :
    (bernoulli m hp hp').avg (fun x => val (x i)) = p := by
  have he (x : Cube m) : val (x i) = 1/2 - (1/2)*chi {i} x := by
    rw [chi_single]; cases x i <;> norm_num [val,bit]
  simp_rw [he, Law.sub, Law.const, Law.smul, bernoulli_chi]; simp; ring

lemma bernoulli_parity (hp : 0 ≤ p) (hp' : p ≤ 1/2) (e : Cube m) :
    (bernoulli m hp hp').avg (fun x => val (parity (support x) e)) =
      (1-(1-2*p)^(support e).card)/2 := by
  have he (x : Cube m) : chi (support x) e = chi (support e) x := by
    unfold chi support; rw [prod_filter, prod_filter]
    apply prod_congr rfl; intro i _; cases x i <;> cases e i <;> simp [bit]
  have hv (x : Cube m) : val (parity (support x) e) = 1/2 - (1/2)*chi (support e) x := by
    rw [← he, ← bit_parity]; cases parity (support x) e <;> norm_num [val,bit]
  simp_rw [hv, Law.sub, Law.const, Law.smul, bernoulli_chi]; ring

lemma heavy_parity (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hγ : 0 < γ) (e : Cube m) (he : γ ≤ p*wt e) :
    γ-γ^2 ≤ (bernoulli m hp hp').avg (fun x => val (parity (support x) e)) := by
  rw [bernoulli_parity]; rw [wt_card] at he
  have h₁ : (1-2*p)^(support e).card ≤ exp (-(2*γ)) := by
    apply le_trans (pow_le_pow_left₀ (show 0 ≤ 1-2*p by linarith)
      (show 1-2*p ≤ exp (-(2*p)) by linarith [add_one_le_exp (-(2*p))]) _)
    rw [← exp_nat_mul, exp_le_exp]; linarith
  have h₂ : exp (-(2*γ)) ≤ 1-2*γ+2*γ^2 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hp : 0 ≤ 1-2*γ+2*γ^2 := by nlinarith [sq_nonneg (1-γ)]
    apply le_trans _ (mul_le_mul_of_nonneg_left (quadratic_le_exp_of_nonneg (by positivity : 0 ≤ 2*γ)) hp)
    nlinarith only [show 0 ≤ γ^4 by positivity]
  linarith
end LPPCP
