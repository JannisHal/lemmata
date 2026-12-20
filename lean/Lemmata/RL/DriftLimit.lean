module

public import Lemmata.RL.Defs
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Order.Filter.AtTopBot.Field

@[expose] public section

namespace Lemmata.RL
open Function Filter
open scoped Topology

/-- A nonnegative error subject to eventual relaxed descent to every positive threshold
vanishes if the total step length diverges. -/
theorem vanishes_of_relaxed_descent {x a : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n)
    (ha : ∀ n, 0 ≤ a n) (ha₁ : ∀ n, a n ≤ 1)
    (hs : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop atTop)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, x (n + 1) ≤ (1 - a n) * x n + a n * ε) :
    Tendsto x atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le (hx n), ?_⟩
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h (ε / 2) (half_pos hε))
  have he : ∃ n ≥ N, x n < ε := by
    by_contra! hlarge
    have hbound : ∀ n ≥ N, x n + (ε / 2) * (∑ i ∈ Finset.range n, a i) ≤
        x N + (ε / 2) * (∑ i ∈ Finset.range N, a i) := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => exact le_rfl
      | succ n hn ih =>
        rw [Finset.sum_range_succ]
        linarith only [ih, hN n hn, mul_le_mul_of_nonneg_left (hlarge n hn) (ha n)]
    obtain ⟨n, hn, hgt⟩ := ((eventually_ge_atTop N).and
      ((hs.const_mul_atTop (half_pos hε)).eventually
        (eventually_gt_atTop (x N + (ε / 2) * (∑ i ∈ Finset.range N, a i))))).exists
    linarith only [hgt, hbound n hn, hx n]
  obtain ⟨n, hn, hlt⟩ := he
  apply eventually_atTop.2
  refine ⟨n, ?_⟩
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => exact hlt
  | succ m hm ih =>
    apply (hN m (hn.trans hm)).trans_lt
    have hmax := max_lt ih (half_lt_self hε)
    calc
      _ ≤ (1 - a m) * max (x m) (ε / 2) + a m * max (x m) (ε / 2) :=
        add_le_add (mul_le_mul_of_nonneg_left (le_max_left ..) (sub_nonneg.mpr (ha₁ m)))
          (mul_le_mul_of_nonneg_left (le_max_right ..) (ha m))
      _ = max (x m) (ε / 2) := by ring
      _ < ε := hmax

/-- Deterministic relaxation of a contraction, with nonsummable effective steps.
No square-summability condition is necessary for this noiseless iteration. -/
theorem relaxed_contraction_limit {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {T : V → V} {v : V} {k : ℝ} (hk : 0 ≤ k) (hk₁ : k < 1)
    (hl : ∀ x y, ‖T x - T y‖ ≤ k * ‖x - y‖) (hv : IsFixedPt T v)
    (x : ℕ → V) (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (ha₁ : ∀ n, a n ≤ 1)
    (hs : Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop atTop)
    (hstep : ∀ n, x (n + 1) = (1 - a n) • x n + a n • T (x n)) :
    Tendsto x atTop (𝓝 v) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hp := sub_pos.mpr hk₁
  apply vanishes_of_relaxed_descent (a := fun n => (1 - k) * a n)
    (fun _ => norm_nonneg _) (fun n => mul_nonneg hp.le (ha n))
    (fun n => (mul_le_of_le_one_left (ha n) (by linarith)).trans (ha₁ n))
  · simpa only [Finset.mul_sum] using hs.const_mul_atTop hp
  intro ε hε
  apply Eventually.of_forall
  intro n
  have hn := sub_nonneg.mpr (ha₁ n)
  have he : x (n+1) - v = (1 - a n) • (x n - v) + a n • (T (x n) - T v) := by
    rw [hstep, hv.eq, smul_sub, smul_sub, sub_smul, one_smul, sub_smul, one_smul]
    abel
  rw [he]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hn, abs_of_nonneg (ha n)]
  linarith only [mul_le_mul_of_nonneg_left (hl (x n) v) (ha n),
    mul_nonneg (mul_nonneg hp.le (ha n)) hε.le]

end Lemmata.RL
