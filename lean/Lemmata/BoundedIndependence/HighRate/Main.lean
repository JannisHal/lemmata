module

public import Lemmata.BoundedIndependence.HighRate.Explicit
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! **Theorem D.1** (explicit split matroids with nearly exponential lower bounds) and the
**explicit part of Theorem D.2** (a fixed inner ratio for maximization factors up to a fixed
`b < 2`, with `(log N)^{5/2}` in place of `(log N)^{5/2} (log log N)^3`). -/
noncomputable section
open Finset Filter
open FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid FixedHost.Rank.SplitMatroid.Power
open scoped Classical
open Real (exp log)
set_option linter.unusedSectionVars false
namespace HighRate
namespace Family

lemma loglog_ge {N : ℕ} (hN : 16 ≤ N) : 1 ≤ log (log N) := by
  have h1 : log (16:ℝ) ≤ log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have h2 : log (16:ℝ) = 4 * log 2 := by
    rw [show (16:ℝ) = 2^4 by norm_num, Real.log_pow]; norm_num
  have h3 := Real.log_two_gt_d9
  have h4 := Real.exp_one_lt_d9
  have h5 : exp 1 ≤ log N := by linarith
  calc (1:ℝ) = log (exp 1) := by rw [Real.log_exp]
    _ ≤ log (log N) := Real.log_le_log (Real.exp_pos 1) h5

lemma nearLog_le {N : ℕ} (hN : 16 ≤ N) : nearLog N ≤ (log N)^(11/2:ℝ) := by
  have hll := loglog_ge hN
  have hl := log_gt_one N hll
  have h0 : 0 ≤ log (log (N:ℝ)) := by linarith
  have h1 : log (log (N:ℝ)) ≤ log N := by
    have := Real.log_le_sub_one_of_pos (show 0 < log (N:ℝ) by linarith); linarith
  have h3 : (log (log (N:ℝ)))^3 ≤ (log N)^3 := pow_le_pow_left₀ h0 h1 3
  unfold nearLog
  calc (log N)^(5/2:ℝ) * (log (log N))^3 ≤ (log N)^(5/2:ℝ) * (log N)^3 :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (log N)^(11/2:ℝ) := by
        rw [show (11/2:ℝ) = 5/2 + 3 by norm_num, Real.rpow_add (by linarith)]
        norm_cast

/-- Polynomials beat powers of the logarithm. -/
lemma dominates {s : ℝ} (hs : 0 < s) (r T : ℝ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, T * (log N)^r ≤ (N:ℝ)^s := by
  have h := (isLittleO_log_rpow_rpow_atTop r hs).def (c := 1/(|T|+1)) (by positivity)
  obtain ⟨X, hX⟩ := eventually_atTop.mp (h.and (eventually_ge_atTop (1:ℝ)))
  refine ⟨⌈X⌉₊ + 1, fun N hN => ?_⟩
  have hNX : X ≤ N := le_trans (Nat.le_ceil X) (by exact_mod_cast (by omega : ⌈X⌉₊ ≤ N))
  obtain ⟨hb, h1⟩ := hX N hNX
  have hl : 0 ≤ log (N:ℝ) := Real.log_nonneg h1
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hb
  have hp : 0 ≤ (N:ℝ)^s := by positivity
  have hq : 0 ≤ (log N)^r := by positivity
  have hT : T ≤ |T| + 1 := by linarith [le_abs_self T]
  calc T * (log N)^r ≤ (|T| + 1) * (log N)^r := mul_le_mul_of_nonneg_right hT hq
    _ ≤ (|T| + 1) * (1/(|T|+1) * (N:ℝ)^s) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (N:ℝ)^s := by field_simp

/-! ### Theorem D.1 -/

/-- **The explicit matroids of Theorem D.1**, for a choice of field enumerations and inner codes
at every level. -/
abbrev explicitMatroid (C : ∀ n, Choice (ratio n) n) (N : ℕ) : Matroid (Fin N) :=
  family ratio ratio_ge C N

/-- **Their independence test.** -/
abbrev explicitTest (C : ∀ n, Choice (ratio n) n) (N : ℕ) (W : Finset (Fin N)) : Bool :=
  oracle ratio C N W

/-- The choice with inner codes obtained by counting. -/
abbrev defaultChoice : ∀ n, Choice (ratio n) n := fun n => Choice.default (ratio_ge n) n

theorem explicit_test (C : ∀ n, Choice (ratio n) n) (N : ℕ) (W : Finset (Fin N)) :
    explicitTest C N W = true ↔ (explicitMatroid C N).Indep W := oracle_iff _ _ C N W

lemma explicit_conversion {N : ℕ} (hN : 16 ≤ N) (hfit : grid (ratio 0) 0 ≤ N) :
    (ratio (level ratio N) : ℝ)^3 * (bits (level ratio N) : ℝ)^(5/2:ℝ) ≤ 384 * nearLog N := by
  apply params_le_nearLog _ _ _ (loglog_ge hN)
  exact (nodeCount_le_grid _ _ (ratio_ge _)).trans (level_fits ratio ratio_ge hfit)

/-- **Theorem D.1, maximization**: at every factor up to `b < 2`, linear and real semidefinite
formulations of maximum-weight bases with zero-one weights need size
`exp(c N / ((log N)^{5/2} (log log N)^3))`; at factor two `2N+2` inequalities suffice. -/
theorem explicit_max {b : ℝ} (hb1 : 1 ≤ b) (hb : b < 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (C : ∀ n, Choice (ratio n) n), ∀ N ≥ N₀,
      Tower.Bounds b (c / nearLog N) (explicitMatroid C N) := by
  have hγ : 0 < (2 - b)/(4*b) := by apply div_pos <;> linarith
  obtain ⟨n₁, h₁⟩ := ratio_cond hγ
  obtain ⟨n₂, h₂⟩ := expo_cond ratio ratio_ge (β₀ := (2 - b)/4) (by linarith)
    (4 * log (1728 / (2 - b))) (n₁ := 1) (fun n hn => ratio_le_bits n hn)
  set n₀ := max (max n₁ n₂) 9 with hn₀
  have hcond : ∀ n ≥ n₀, 8 * ratio n ≤ nodeCount n ∧ bits n ≤ half (ratio n) n ∧
      1/(ratio n : ℝ) + 1/(rank (ratio n) n : ℝ) ≤ (2 - b)/(4*b) ∧
      4 * log (1728 / (2 - b)) ≤ expo ((2 - b)/4) (ratio n) n := by
    intro n hn
    have hn9 : 9 ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨hK, hh⟩ := shape_cond ratio ratio_ge hn9 (ratio_le_bits n (by omega))
    exact ⟨hK, hh, h₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn),
      h₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)⟩
  have hr := Rank.rate_pos
  set c₁ := Rank.rate * ((2 - b)/4/2)^(3/2:ℝ) with hc₁
  have hc₁p : 0 < c₁ := by rw [hc₁]; apply mul_pos hr; apply Real.rpow_pos_of_pos; linarith
  refine ⟨c₁ / (4096 * 384), div_pos hc₁p (by norm_num),
    max (max (grid (ratio n₀) n₀) (grid (ratio 0) 0)) 16, fun C N hN => ?_⟩
  have hNa : grid (ratio n₀) n₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : grid (ratio 0) 0 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc : 16 ≤ N := le_trans (le_max_right _ _) hN
  have H := assemble_max ratio ratio_ge C hb1 hb grid_succ_le hcond hNa hNb
  refine bounds_mono H ?_
  have hconv := explicit_conversion hNc hNb
  have hpos : 0 < (ratio (level ratio N) : ℝ)^3 * (bits (level ratio N) : ℝ)^(5/2:ℝ) := by
    have : (0:ℝ) < ratio (level ratio N) := by exact_mod_cast (show 0 < ratio (level ratio N) by
      have := ratio_ge (level ratio N); omega)
    positivity
  have hnl := nearLog_pos N (loglog_ge hNc)
  rw [div_div, div_le_div_iff₀ (by positivity) (by rw [mul_assoc]; exact mul_pos (by norm_num) hpos)]
  nlinarith

/-- **Theorem D.1, minimum cost** with zero-one costs, in the trade-off form of `FixedHost`. -/
theorem explicit_min :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (C : ∀ n, Choice (ratio n) n), ∀ N ≥ N₀,
      Tradeoff (c / nearLog N) N (explicitMatroid C N) := by
  obtain ⟨n₁, h₁⟩ := ratio_cond (γ := 1/4) (by norm_num)
  set n₀ := max n₁ 9 with hn₀
  have hcond : ∀ n ≥ n₀, 8 * ratio n ≤ nodeCount n ∧ bits n ≤ half (ratio n) n ∧
      1/(ratio n : ℝ) + 1/(rank (ratio n) n : ℝ) ≤ 1/4 := by
    intro n hn
    have hn9 : 9 ≤ n := le_trans (le_max_right _ _) hn
    obtain ⟨hK, hh⟩ := shape_cond ratio ratio_ge hn9 (ratio_le_bits n (by omega))
    exact ⟨hK, hh, h₁ n (le_trans (le_max_left _ _) hn)⟩
  have hr := Rank.rate_pos
  set c₂ := Rank.rate * (1/16:ℝ)^(3/2:ℝ) with hc₂
  have hc₂p : 0 < c₂ := by rw [hc₂]; positivity
  refine ⟨c₂ / (1024 * 384), div_pos hc₂p (by norm_num),
    max (max (grid (ratio n₀) n₀) (grid (ratio 0) 0)) 16, fun C N hN => ?_⟩
  have hNa : grid (ratio n₀) n₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : grid (ratio 0) 0 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc : 16 ≤ N := le_trans (le_max_right _ _) hN
  have H := assemble_min ratio ratio_ge C grid_succ_le hcond hNa hNb
  refine tradeoff_mono H ?_
  have hconv := explicit_conversion hNc hNb
  have hpos : 0 < (ratio (level ratio N) : ℝ)^3 * (bits (level ratio N) : ℝ)^(5/2:ℝ) := by
    have : (0:ℝ) < ratio (level ratio N) := by exact_mod_cast (show 0 < ratio (level ratio N) by
      have := ratio_ge (level ratio N); omega)
    positivity
  have hnl := nearLog_pos N (loglog_ge hNc)
  rw [div_div, div_le_div_iff₀ (by positivity) (by rw [mul_assoc]; exact mul_pos (by norm_num) hpos)]
  nlinarith

/-- **Theorem D.1, polytopes**: every convex set between the base polytope and the independence
polytope (in particular either polytope) needs `exp(c N / ((log N)^{5/2} (log log N)^3))`
inequalities in any linear extension and at least this size in any real PSD lift. -/
theorem explicit_exact :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (C : ∀ n, Choice (ratio n) n), ∀ N ≥ N₀,
      exactSize (explicitMatroid C N) (c / nearLog N) := by
  obtain ⟨c, hc, N₀, h⟩ := explicit_max (b := 1) le_rfl (by norm_num)
  exact ⟨c, hc, N₀, fun C N hN => (h C N hN).exactSize le_rfl⟩

/-- Minimum cost from the trade-off, for factors `1 ≤ α ≤ C N^{a₀}` with `a₀ < 2/3`. -/
theorem growing_of_tradeoff (ℓ : ℕ → ℝ) (hℓ : ∀ N ≥ 16, 0 < ℓ N ∧ ℓ N ≤ (log N)^(11/2:ℝ))
    {c C a₀ : ℝ} (hc : 0 < c) (hC : 1 ≤ C) (ha : a₀ < 2/3) (N₁ : ℕ) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ M : ∀ N, Matroid (Fin N),
      (∀ N ≥ N₁, Tradeoff (c / ℓ N) N (M N)) → ∀ N ≥ N₀,
      ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (α : ℝ),
        1 ≤ α → α ≤ C * (N:ℝ)^a₀ →
        (MinLP (M N) P R α → exp (c' * (N:ℝ)^(1 - 3/2*a₀) / ℓ N) ≤ Fintype.card R) ∧
        (MinSDP (M N) P R α → exp (c' * (N:ℝ)^(1 - 3/2*a₀) / ℓ N) ≤ Fintype.card R) := by
  set c' := c / (4 * C^(3/2:ℝ)) with hc'
  have hCp : 0 < C := by linarith
  have hc'p : 0 < c' := by positivity
  have hs : 0 < 1 - 3/2*a₀ := by linarith
  obtain ⟨N₂, h₂⟩ := dominates hs (13/2) ((log (1728 * C) + 1) / c')
  refine ⟨c', hc'p, max (max N₁ N₂) 16, fun M H N hN P R _ _ _ α hα hαC => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN2 : N₂ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN16 : 16 ≤ N := le_trans (le_max_right _ _) hN
  have hll := loglog_ge hN16
  have hl := log_gt_one N hll
  obtain ⟨hnl, hnear⟩ := hℓ N hN16
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNp : (0:ℝ) < N := by linarith
  set x := c' * (N:ℝ)^(1 - 3/2*a₀) / ℓ N with hx
  have hxp : 0 < x := by positivity
  -- the exponent of the trade-off dominates 4x
  have h4x : 4 * x ≤ c / ℓ N * N / α^(3/2:ℝ) := by
    have hαp : 0 < α := by linarith
    have hα32 : α^(3/2:ℝ) ≤ C^(3/2:ℝ) * (N:ℝ)^(3/2*a₀) := by
      have := Real.rpow_le_rpow hαp.le hαC (by norm_num : (0:ℝ) ≤ 3/2)
      rwa [Real.mul_rpow hCp.le (by positivity), ← Real.rpow_mul hNp.le,
        show a₀ * (3/2) = 3/2*a₀ by ring] at this
    have hsplit : (N:ℝ) = (N:ℝ)^(1 - 3/2*a₀) * (N:ℝ)^(3/2*a₀) := by
      rw [← Real.rpow_add hNp]; simp
    have hpos : 0 < α^(3/2:ℝ) := by positivity
    rw [le_div_iff₀ hpos]
    calc 4 * x * α^(3/2:ℝ) ≤ 4 * x * (C^(3/2:ℝ) * (N:ℝ)^(3/2*a₀)) :=
          mul_le_mul_of_nonneg_left hα32 (by positivity)
      _ = c / ℓ N * ((N:ℝ)^(1 - 3/2*a₀) * (N:ℝ)^(3/2*a₀)) := by
          rw [hx, hc']; field_simp
      _ = c / ℓ N * N := by rw [← hsplit]
  -- the factor is absorbed
  have habs : 1728 * α ≤ exp x := by
    have hb := h₂ N hN2
    have hl0 : 0 ≤ log (N:ℝ) := by linarith
    have hlog : log (1728 * C * (N:ℝ)^a₀) ≤ x := by
      rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hNp]
      have hL : 0 ≤ log (1728 * C) := Real.log_nonneg (by nlinarith)
      have h1 : log (1728 * C) + a₀ * log N ≤ (log (1728 * C) + 1) * log N := by
        nlinarith
      have h2 : (log N)^(11/2:ℝ) * log N = (log N)^(13/2:ℝ) := by
        rw [show (13/2:ℝ) = 11/2 + 1 by norm_num, Real.rpow_add (by linarith), Real.rpow_one]
      have h3 : (log (1728 * C) + 1) * log N * ℓ N ≤
          (log (1728 * C) + 1) * (log N)^(13/2:ℝ) := by
        rw [← h2]
        have := mul_le_mul_of_nonneg_left hnear (show 0 ≤ (log (1728 * C) + 1) * log N by positivity)
        nlinarith
      have h4 : (log (1728 * C) + 1) * (log N)^(13/2:ℝ) ≤ c' * (N:ℝ)^(1 - 3/2*a₀) := by
        have := hb
        rw [div_mul_eq_mul_div, div_le_iff₀ hc'p] at this
        linarith
      rw [hx, le_div_iff₀ hnl]
      nlinarith
    have hα' : 1728 * α ≤ 1728 * C * (N:ℝ)^a₀ := by linarith
    calc 1728 * α ≤ 1728 * C * (N:ℝ)^a₀ := hα'
      _ = exp (log (1728 * C * (N:ℝ)^a₀)) := (Real.exp_log (by positivity)).symm
      _ ≤ exp x := Real.exp_le_exp.mpr hlog
  obtain ⟨hL, hS⟩ := H N hN1 P R α hα
  have key : ∀ s : ℕ, target (c / ℓ N) N α ≤ prefactor s α → exp x ≤ s := by
    intro s hts
    apply SplitMatroid.four x hxp (by linarith) (Nat.cast_nonneg _) habs
    exact (Real.exp_le_exp.mpr h4x).trans hts
  exact ⟨fun D => key _ (hL D), fun D => key _ (hS D)⟩

/-- **Theorem D.1, minimum cost** for zero-one costs and factors `1 ≤ α ≤ C N^{a₀}`,
`a₀ < 2/3`; for fixed `α` take `a₀ = 0`. -/
theorem explicit_min_growing {C a₀ : ℝ} (hC : 1 ≤ C) (ha : a₀ < 2/3) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ (Ch : ∀ n, Choice (ratio n) n), ∀ N ≥ N₀,
      ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (α : ℝ),
        1 ≤ α → α ≤ C * (N:ℝ)^a₀ →
        (MinLP (explicitMatroid Ch N) P R α →
          exp (c' * (N:ℝ)^(1 - 3/2*a₀) / nearLog N) ≤ Fintype.card R) ∧
        (MinSDP (explicitMatroid Ch N) P R α →
          exp (c' * (N:ℝ)^(1 - 3/2*a₀) / nearLog N) ≤ Fintype.card R) := by
  obtain ⟨c, hc, N₁, H⟩ := explicit_min
  obtain ⟨c', hc', N₀, G⟩ := growing_of_tradeoff nearLog
    (fun N hN => ⟨nearLog_pos N (loglog_ge hN), nearLog_le hN⟩) hc hC ha N₁
  exact ⟨c', hc', N₀, fun Ch => G (explicitMatroid Ch) (H Ch)⟩

end Family
end HighRate
