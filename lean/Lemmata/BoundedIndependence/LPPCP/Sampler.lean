module

public import Lemmata.BoundedIndependence.LPPCP.Bernoulli
public import Lemmata.BoundedIndependence.LPPCP.Host

/-! Corollary 9: existence of a single sparse parity matrix which works for every
heavy vector at once. The sample size is an explicit O_γ(m (1+log m)). -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Real
namespace LPPCP
variable {m M : ℕ} {p γ δ : ℝ}

def sampleSize (m : ℕ) (γ : ℝ) : ℕ := ⌈32*(m:ℝ)*(1+log m) / γ^4⌉₊

lemma sampleSize_pos (hm : 0 < m) (hg : 0 < γ) : 0 < sampleSize m γ := by
  have := log_nonneg (by exact_mod_cast hm : (1:ℝ) ≤ m)
  exact Nat.ceil_pos.mpr (by positivity)

private lemma union_bound (hm : 0 < m) (hg : 0 < γ) (hg' : γ ≤ 1) (hp : γ ≤ p*m)
    (hM : sampleSize m γ ≤ M) :
    2^m * exp (M * (-(γ^4)/8)) + m * exp (M * (-(γ^2)*p/8)) < 1 := by
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hl := log_nonneg hm'
  have he := (div_le_iff₀ (by positivity : 0 < γ^4)).mp (Nat.le_of_ceil_le hM)
  have h₁ : 2^m * exp (M * (-(γ^4)/8)) ≤ exp (-3) := by
    apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) m) (by positivity))
    rw [← exp_nat_mul, ← exp_add, exp_le_exp]
    nlinarith only [he,hm',mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hl]
  have h₂ : m * exp (M * (-(γ^2)*p/8)) ≤ exp (-3) := by
    conv_lhs => lhs; rw [← exp_log (by positivity : (0:ℝ) < m)]
    rw [← exp_add, exp_le_exp]
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < m)
    nlinarith only [he, Nat.cast_nonneg (α := ℝ) m, mul_nonneg (Nat.cast_nonneg (α := ℝ) m) hl,
      mul_le_mul_of_nonneg_left hp (by positivity : (0:ℝ) ≤ M*γ^2),
      mul_le_mul_of_nonneg_left hg' (by positivity : (0:ℝ) ≤ M*γ^3)]
  have h₃ : exp (-3) ≤ 1/4 := by
    rw [exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]; linarith [add_one_le_exp 3]
  linarith

lemma sampler_exists (hm : 0 < m) (hg : 0 < γ) (hg' : γ ≤ 1/8)
    (hd : 1 ≤ δ*m) (hd' : δ ≤ 1) (hM : sampleSize m γ ≤ M) :
    ∃ B : System m M, Sampler B δ ((1+γ)*γ/δ) (γ-2*γ^2) := by
  have hm' : (0:ℝ) < m := by positivity
  have hδ : 0 < δ := pos_of_mul_pos_left (by linarith : 0 < δ*m) hm'.le
  have hM' := (sampleSize_pos hm hg).trans_le hM
  let p := γ/(δ*m)
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hpm : γ ≤ p*m := by
    unfold p; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left hd'
      (by positivity : (0:ℝ) ≤ γ*m)]
  let s := γ-2*γ^2
  let μ := bernoulli m hp hp'
  let ν := μ.iid M
  let F := fun (e : Cube m) (x : Cube m) => parity (support x) e
  let lo := fun (e : Cube m) (X : Fin M → Cube m) =>
    if δ ≤ wt e / m then penalty (F e) (-(γ^2)/4) s X else 0
  let hi := fun (i : Fin m) (X : Fin M → Cube m) =>
    penalty (fun x => x i) (γ/4) ((1+γ)*p) X
  have hlo (e : Cube m) : ν.avg (lo e) ≤ exp (M * (-(γ^4)/8)) := by
    by_cases h : δ ≤ wt e / m
    · have he : γ ≤ p*wt e := by
        unfold p; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left ((le_div_iff₀ hm').mp h) hg.le
      have hx : γ-γ^2 ≤ μ.avg (fun x => val (F e x)) := heavy_parity hp hp' hg e he
      have hy : μ.avg (fun x => val (F e x)) ≤ 1 := μ.bound fun _ => val_le _
      simp only [lo, ite_eq_left h]
      apply penalty_bound μ (F e) M (by nlinarith)
      unfold s
      nlinarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg γ),
        mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ γ^4)]
    · simp [lo,h, (exp_pos _).le]
  have hhi (i : Fin m) : ν.avg (hi i) ≤ exp (M * (-(γ^2)*p/8)) := by
    apply penalty_bound μ (fun x => x i) M (by linarith)
    rw [bernoulli_bit hp hp' i]; exact le_of_eq (by ring)
  have hcost : ν.avg (fun X => (∑ e, lo e X) + ∑ i, hi i X) < 1 := by
    rw [Law.add, Law.sum, Law.sum]
    apply lt_of_le_of_lt (add_le_add (sum_le_sum (fun e _ => hlo e)) (sum_le_sum (fun i _ => hhi i)))
    simpa [nsmul_eq_mul] using union_bound hm hg (by linarith) hpm hM
  obtain ⟨X,hX⟩ := ν.exists_lt hcost
  have hn (e) : 0 ≤ lo e X := by unfold lo penalty; split <;> positivity
  have hn' (i) : 0 ≤ hi i X := (exp_pos _).le
  let B : System m M := fun j => support (X j)
  refine ⟨B,?_,?_⟩
  · intro i
    have he := (single_le_sum (f := fun i => hi i X) (fun i _ => hn' i) (mem_univ i)).trans_lt
      ((le_add_of_nonneg_left (sum_nonneg fun e _ => hn e)).trans_lt hX)
    unfold hi penalty at he; rw [exp_lt_one_iff] at he
    have hx := neg_of_mul_neg_right he (by positivity)
    have hq : density B i = (∑ j, val (X j i)) / M := by
      simp [density, B, support, val, div_eq_inv_mul]
    rw [hq, show (1+γ)*γ/δ/m = (1+γ)*p by unfold p; ring, div_le_iff₀ (by positivity)]
    linarith
  · intro e he
    have h := (single_le_sum (f := fun e => lo e X) (fun e _ => hn e) (mem_univ e)).trans_lt
      ((le_add_of_nonneg_right (sum_nonneg fun i _ => hn' i)).trans_lt hX)
    unfold lo penalty at h; rw [ite_eq_left he, exp_lt_one_iff] at h
    have hz : -(γ^2)/4 < 0 := by nlinarith
    have hx := pos_of_mul_neg_right h hz.le
    change s ≤ (∑ j, val (F e (X j))) / M
    rw [le_div_iff₀ (by positivity)]; linarith
end LPPCP
