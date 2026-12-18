module

public import Lemmata.BoundedIndependence.Paper.Hoeffding
public import Lemmata.BoundedIndependence.LPPCP.Sampler
public import Mathlib

/-!
# A graded parity sampler for one block (proof of Theorem 8.1 of the companion paper)

Sample each coordinate of a mask independently with probability `a/d`. For an error of weight `l`
a single mask is odd with probability at least `a min(l/d, 1) - a²`. Hoeffding's inequality and a
union bound over all words and all coordinates give a list of `M` masks whose observed odd fraction
is at least `a min(l/d, 1) - 2a²` for every word, and in which every coordinate has density at most
`(a + a²)/d`.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset Real

namespace Paper.BlockSampler
open LPPCP

/-- **The graded sampler.** -/
theorem graded_sampler {m d M : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) {a : ℝ} (ha : 0 < a)
    (ha8 : a ≤ 1/8) (hM : 4 * ((m:ℝ)+1)^3 / a^4 ≤ M) :
    ∃ B : System m M, (∀ i, density B i ≤ (a + a^2) / d) ∧
      ∀ e : Cube m, a * min (wt e / d) 1 - 2 * a^2 ≤ wt (eval B e) / M := by
  have hdR : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hmR : (d:ℝ) ≤ m := by exact_mod_cast hdm
  have hm1 : (1:ℝ) ≤ m := hdR.trans hmR
  set p := a / d with hpdef
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1/2 := by
    rw [hpdef, div_le_iff₀ (by linarith)]; nlinarith
  set μ := bernoulli m hp0 hp1
  set ν := μ.iid M
  have hM4 : 4 * ((m:ℝ)+1)^3 ≤ M * a^4 := by rw [div_le_iff₀ (by positivity)] at hM; linarith
  have hMpos : (0:ℝ) < M := by
    have : (0:ℝ) < 4 * ((m:ℝ)+1)^3 / a^4 := by positivity
    linarith
  -- the features
  let odd : Cube m → Cube m → ℝ := fun e x => val (parity (support x) e)
  let bit' : Fin m → Cube m → ℝ := fun i x => val (x i)
  have hodd (e : Cube m) : a * min (wt e / d) 1 - a^2 ≤ μ.avg (odd e) := by
    set γ := a * min (wt e / d) 1
    have hγa : γ ≤ a := by
      have : min (wt e / d) 1 ≤ 1 := min_le_right _ _
      nlinarith
    have hwt0 : 0 ≤ wt e := sum_nonneg fun i _ => val_nn _
    have hmin : 0 ≤ min (wt e / d) 1 := le_min (div_nonneg hwt0 (by linarith)) zero_le_one
    rcases (show 0 ≤ γ from mul_nonneg ha.le hmin).eq_or_lt with h0 | hγ
    · rw [← h0]
      have : 0 ≤ μ.avg (odd e) := by
        simp only [Law.avg]; exact sum_nonneg fun x _ => mul_nonneg (μ.nonneg x) (val_nn _)
      nlinarith
    · have hle : γ ≤ p * wt e := by
        rw [hpdef]
        calc γ ≤ a * (wt e / d) := mul_le_mul_of_nonneg_left (min_le_left _ _) ha.le
          _ = a / d * wt e := by ring
      have h := heavy_parity hp0 hp1 hγ e hle
      have : γ^2 ≤ a^2 := by nlinarith
      linarith
  have hbitm (i : Fin m) : μ.avg (bit' i) = p := bernoulli_bit hp0 hp1 i
  -- bad events
  let badE : Cube m → (Fin M → Cube m) → ℝ := fun e X =>
    exp (4 * a^2 * ((∑ k, (1 - odd e (X k))) - M * (μ.avg (fun x => 1 - odd e x) + a^2)))
  let badI : Fin m → (Fin M → Cube m) → ℝ := fun i X =>
    exp (4 * (a^2 / d) * ((∑ k, bit' i (X k)) - M * (μ.avg (bit' i) + a^2 / d)))
  have hrange (e : Cube m) : ∀ x, 0 ≤ 1 - odd e x ∧ 1 - odd e x ≤ 1 := fun x =>
    ⟨by have := val_le (parity (support x) e); simp only [odd]; linarith,
     by have := val_nn (parity (support x) e); simp only [odd]; linarith⟩
  have hE (e : Cube m) : ν.avg (badE e) ≤ exp (-(2 * M * (a^2)^2)) :=
    Hoeffding.iid_tail μ (fun x => 1 - odd e x) (hrange e) M (a^2)
  have hI (i : Fin m) : ν.avg (badI i) ≤ exp (-(2 * M * (a^2 / d)^2)) :=
    Hoeffding.iid_tail μ (bit' i) (fun x => ⟨val_nn _, val_le _⟩) M (a^2 / d)
  have htot : ν.avg (fun X => (∑ e, badE e X) + ∑ i, badI i X) < 1 := by
    rw [Law.add, Law.sum, Law.sum]
    have h1 : ∑ e, ν.avg (badE e) ≤ exp (-1) := by
      calc ∑ e, ν.avg (badE e) ≤ ∑ _e : Cube m, exp (-(2 * M * (a^2)^2)) := sum_le_sum fun e _ => hE e
        _ = 2^m * exp (-(2 * M * (a^2)^2)) := by simp
        _ ≤ exp m * exp (-(m + 1)) := by
            apply mul_le_mul _ (exp_le_exp.mpr _) (exp_pos _).le (exp_pos _).le
            · have h2 : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp (1:ℝ)]
              calc (2:ℝ)^m ≤ (exp 1)^m := pow_le_pow_left₀ (by norm_num) h2 m
                _ = exp m := by rw [← exp_nat_mul, mul_one]
            · have hp1 : (1:ℝ) ≤ ((m:ℝ)+1)^2 := one_le_pow₀ (by linarith)
              have : ((m:ℝ) + 1) ≤ 4 * ((m:ℝ)+1)^3 := by
                nlinarith [mul_le_mul_of_nonneg_left hp1 (by linarith : (0:ℝ) ≤ (m:ℝ)+1)]
              nlinarith
        _ = exp (-1) := by rw [← exp_add]; ring_nf
    have h2 : ∑ i, ν.avg (badI i) ≤ exp (-1) := by
      calc ∑ i, ν.avg (badI i) ≤ ∑ _i : Fin m, exp (-(2 * M * (a^2 / d)^2)) := sum_le_sum fun i _ => hI i
        _ = m * exp (-(2 * M * (a^2 / d)^2)) := by simp
        _ ≤ exp m * exp (-(m + 1)) := by
            apply mul_le_mul _ (exp_le_exp.mpr _) (exp_pos _).le (exp_pos _).le
            · linarith [add_one_le_exp (m:ℝ)]
            · have hd2 : (d:ℝ)^2 ≤ ((m:ℝ)+1)^2 := by nlinarith
              have hk : 2 * M * (a^2 / d)^2 = 2 * (M * a^4) / d^2 := by field_simp
              rw [hk]
              have : ((m:ℝ) + 1) * (d:ℝ)^2 ≤ 2 * (M * a^4) := by
                have : ((m:ℝ)+1) * (d:ℝ)^2 ≤ ((m:ℝ)+1)^3 := by
                  calc ((m:ℝ)+1) * (d:ℝ)^2 ≤ ((m:ℝ)+1) * ((m:ℝ)+1)^2 := by gcongr
                    _ = ((m:ℝ)+1)^3 := by ring
                nlinarith
              have hdpos : (0:ℝ) < d^2 := by positivity
              rw [neg_le_neg_iff, le_div_iff₀ hdpos]; linarith
        _ = exp (-1) := by rw [← exp_add]; ring_nf
    have h3 : exp (-1) < 1/2 := by
      rw [exp_neg, inv_lt_comm₀ (exp_pos _) (by norm_num)]
      linarith [add_one_le_exp (1:ℝ), exp_one_gt_d9]
    linarith
  obtain ⟨X, hX⟩ := ν.exists_lt htot
  have hnE (e : Cube m) : 0 ≤ badE e X := (exp_pos _).le
  have hnI (i : Fin m) : 0 ≤ badI i X := (exp_pos _).le
  let B : System m M := fun k => support (X k)
  refine ⟨B, fun i => ?_, fun e => ?_⟩
  · have hi := (single_le_sum (f := fun i => badI i X) (fun i _ => hnI i) (mem_univ i)).trans_lt
      ((le_add_of_nonneg_left (sum_nonneg fun e _ => hnE e)).trans_lt hX)
    simp only [badI] at hi; rw [exp_lt_one_iff] at hi
    have hx := neg_of_mul_neg_right hi (by positivity)
    have hq : density B i = (∑ k, bit' i (X k)) / M := by
      simp [density, B, support, bit', LPPCP.val, div_eq_inv_mul]
    rw [hbitm i] at hx
    rw [hq, div_le_iff₀ hMpos]
    have : (a + a^2) / d = p + a^2 / d := by rw [hpdef]; ring
    rw [this]; linarith
  · have he := (single_le_sum (f := fun e => badE e X) (fun e _ => hnE e) (mem_univ e)).trans_lt
      ((le_add_of_nonneg_right (sum_nonneg fun i _ => hnI i)).trans_lt hX)
    simp only [badE] at he; rw [exp_lt_one_iff] at he
    have hx := neg_of_mul_neg_right he (by positivity)
    have hlin : μ.avg (fun x => 1 - odd e x) = 1 - μ.avg (odd e) := by
      rw [Law.sub, Law.const]
    have hwt : wt (eval B e) = ∑ k, odd e (X k) := by
      simp [wt, eval, B, odd, parity]
    rw [hwt, le_div_iff₀ hMpos]
    rw [hlin] at hx
    simp only [sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hx
    have := hodd e
    nlinarith

end Paper.BlockSampler

end Lemmata.BoundedIndependence
