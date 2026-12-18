module

public import Lemmata.BoundedIndependence.HighRate.Main
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! **Explicit part of Theorem D.2.** If the sequence may depend on a fixed cutoff `1 ≤ b < 2`,
a fixed inner ratio `a` with `1/a < (2-b)/(4b)` gives the bounds of Theorem D.1 for all
maximization factors up to `b`, with `(log N)^{5/2}` in place of `(log N)^{5/2} (log log N)^3`. -/
noncomputable section
open Finset Filter
open FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid FixedHost.Rank.SplitMatroid.Power
open scoped Classical
open Real (exp log)
set_option linter.unusedSectionVars false
namespace HighRate
namespace Family

/-- The fixed ratio used for the cutoff `b`. -/
def cutoffRatio (b : ℝ) : ℕ := max 8 (⌈8 * b / (2 - b)⌉₊ + 1)

lemma cutoffRatio_ge (b : ℝ) : 8 ≤ cutoffRatio b := le_max_left _ _

lemma cutoff_two (b : ℝ) : ∀ n : ℕ, 2 ≤ (fun _ : ℕ => cutoffRatio b) n :=
  fun _ => le_trans (by norm_num) (cutoffRatio_ge b)

lemma cutoffRatio_gap {b : ℝ} (hb1 : 1 ≤ b) (hb : b < 2) :
    1/(cutoffRatio b : ℝ) < (2 - b)/(4*b) := by
  have h1 : (⌈8 * b / (2 - b)⌉₊ : ℝ) + 1 ≤ cutoffRatio b := by
    exact_mod_cast le_max_right 8 (⌈8 * b / (2 - b)⌉₊ + 1)
  have h2 : 8 * b / (2 - b) ≤ ⌈8 * b / (2 - b)⌉₊ := Nat.le_ceil _
  have h0 : (0:ℝ) ≤ 8 * b / (2 - b) := div_nonneg (by linarith) (by linarith)
  have hpos : (0:ℝ) < cutoffRatio b := by linarith
  have h3 : 4 * b / (2 - b) < cutoffRatio b := by
    have : 4 * b / (2 - b) ≤ 8 * b / (2 - b) := by
      apply div_le_div_of_nonneg_right _ (by linarith); linarith
    linarith
  rw [div_lt_div_iff₀ hpos (by linarith)]
  rw [div_lt_iff₀ (by linarith)] at h3
  linarith

lemma cutoffRatio_quarter (b : ℝ) : 1/(cutoffRatio b : ℝ) < 1/4 := by
  have : (8:ℝ) ≤ cutoffRatio b := by exact_mod_cast cutoffRatio_ge b
  rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- **The explicit matroids for the cutoff `b`**, for a choice at every level. -/
abbrev cutoffMatroid (b : ℝ) (C : ∀ n, Choice (cutoffRatio b) n) (N : ℕ) : Matroid (Fin N) :=
  family (fun _ => cutoffRatio b) (cutoff_two b) C N

/-- **Their independence test.** -/
abbrev cutoffTest (b : ℝ) (C : ∀ n, Choice (cutoffRatio b) n) (N : ℕ) (W : Finset (Fin N)) :
    Bool :=
  oracle (fun _ => cutoffRatio b) C N W

theorem cutoff_test (b : ℝ) (C : ∀ n, Choice (cutoffRatio b) n) (N : ℕ) (W : Finset (Fin N)) :
    cutoffTest b C N W = true ↔ (cutoffMatroid b C N).Indep W := oracle_iff _ _ C N W

lemma bits_pow_le (n N : ℕ) (hN : nodeCount n ≤ N) :
    (bits n : ℝ)^(5/2:ℝ) ≤ 6 * (log N)^(5/2:ℝ) := by
  have hb := bits_le_log n N hN
  have hb0 : (0:ℝ) ≤ bits n := by positivity
  have hlogN : 0 ≤ log (N : ℝ) := by
    have : (0:ℝ) < bits n := by positivity
    linarith
  have h2 : (bits n : ℝ)^(5/2:ℝ) ≤ (2 * log N)^(5/2:ℝ) :=
    Real.rpow_le_rpow hb0 hb (by norm_num)
  have h3 : (2 * log (N:ℝ))^(5/2:ℝ) = 2^(5/2:ℝ) * (log N)^(5/2:ℝ) :=
    Real.mul_rpow (by norm_num) hlogN
  have h4 : (2:ℝ)^(5/2:ℝ) ≤ 6 := by
    have : (2:ℝ)^(5/2:ℝ) = 4 * Real.sqrt 2 := by
      rw [show (5/2:ℝ) = 2 + 1/2 by norm_num, Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]
      norm_num
    rw [this]
    have : Real.sqrt 2 ≤ 3/2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    linarith
  have h5 : 0 ≤ (log N : ℝ)^(5/2:ℝ) := by positivity
  rw [h3] at h2
  nlinarith

lemma cutoff_conversion (b : ℝ) {N : ℕ}
    (hfit : grid (cutoffRatio b) 0 ≤ N) :
    (cutoffRatio b : ℝ)^3 * (bits (level (fun _ => cutoffRatio b) N) : ℝ)^(5/2:ℝ) ≤
      6 * (cutoffRatio b : ℝ)^3 * (log N)^(5/2:ℝ) := by
  have h := bits_pow_le (level (fun _ => cutoffRatio b) N) N
    ((nodeCount_le_grid _ _ (cutoff_two b 0)).trans
      (level_fits (fun _ => cutoffRatio b) (cutoff_two b) hfit))
  have : (0:ℝ) ≤ (cutoffRatio b : ℝ)^3 := by positivity
  nlinarith

lemma logpow_pos {N : ℕ} (hN : 16 ≤ N) : 0 < (log N)^(5/2:ℝ) := by
  have := log_gt_one N (loglog_ge hN)
  positivity

/-- **Theorem D.2 (explicit part), maximization.** -/
theorem cutoff_max {b : ℝ} (hb1 : 1 ≤ b) (hb : b < 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (C : ∀ n, Choice (cutoffRatio b) n), ∀ N ≥ N₀,
      Tower.Bounds b (c / (log N)^(5/2:ℝ)) (cutoffMatroid b C N) := by
  set a := cutoffRatio b with ha
  have ha8 : 8 ≤ a := cutoffRatio_ge b
  obtain ⟨n₁, h₁⟩ := fixed_cond (cutoffRatio_gap hb1 hb) (by omega)
  obtain ⟨n₂, h₂⟩ := expo_cond (fun _ => a) (cutoff_two b) (β₀ := (2 - b)/4) (by linarith)
    (4 * log (1728 / (2 - b))) (n₁ := a) (fun n hn => by unfold bits; omega)
  set n₀ := max (max n₁ n₂) (max 9 a) with hn₀
  have hcond : ∀ n ≥ n₀, 8 * a ≤ nodeCount n ∧ bits n ≤ half a n ∧
      1/(a : ℝ) + 1/(rank a n : ℝ) ≤ (2 - b)/(4*b) ∧
      4 * log (1728 / (2 - b)) ≤ expo ((2 - b)/4) a n := by
    intro n hn
    have hn9 : 9 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hna : a ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    obtain ⟨hK, hh⟩ := shape_cond (fun _ => a) (cutoff_two b) hn9 (by unfold bits; omega)
    exact ⟨hK, hh, h₁ n (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn),
      h₂ n (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn)⟩
  have hr := Rank.rate_pos
  set c₁ := Rank.rate * ((2 - b)/4/2)^(3/2:ℝ) with hc₁
  have hc₁p : 0 < c₁ := by rw [hc₁]; apply mul_pos hr; apply Real.rpow_pos_of_pos; linarith
  have har : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  refine ⟨c₁ / (4096 * (6 * (a:ℝ)^3)), div_pos hc₁p (by positivity),
    max (max (grid a n₀) (grid a 0)) 16, fun C N hN => ?_⟩
  have hNa : grid a n₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : grid a 0 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc : 16 ≤ N := le_trans (le_max_right _ _) hN
  have H := assemble_max (fun _ => a) (cutoff_two b) C hb1 hb (fun n => grid_succ_le_fixed a n)
    hcond hNa hNb
  refine bounds_mono H ?_
  have hconv := cutoff_conversion b hNb
  have hpos : 0 < (a : ℝ)^3 * (bits (level (fun _ => a) N) : ℝ)^(5/2:ℝ) := by positivity
  have hl := logpow_pos hNc
  rw [div_div, div_le_div_iff₀ (by positivity) (by rw [mul_assoc]; exact mul_pos (by norm_num) hpos)]
  nlinarith

/-- **Theorem D.2 (explicit part), minimum cost** with zero-one costs. -/
theorem cutoff_min (b : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (C : ∀ n, Choice (cutoffRatio b) n), ∀ N ≥ N₀,
      Tradeoff (c / (log N)^(5/2:ℝ)) N (cutoffMatroid b C N) := by
  set a := cutoffRatio b with ha
  have ha8 : 8 ≤ a := cutoffRatio_ge b
  obtain ⟨n₁, h₁⟩ := fixed_cond (cutoffRatio_quarter b) (by omega)
  set n₀ := max n₁ (max 9 a) with hn₀
  have hcond : ∀ n ≥ n₀, 8 * a ≤ nodeCount n ∧ bits n ≤ half a n ∧
      1/(a : ℝ) + 1/(rank a n : ℝ) ≤ 1/4 := by
    intro n hn
    have hn9 : 9 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
    have hna : a ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
    obtain ⟨hK, hh⟩ := shape_cond (fun _ => a) (cutoff_two b) hn9 (by unfold bits; omega)
    exact ⟨hK, hh, h₁ n (le_trans (le_max_left _ _) hn)⟩
  have hr := Rank.rate_pos
  set c₂ := Rank.rate * (1/16:ℝ)^(3/2:ℝ) with hc₂
  have hc₂p : 0 < c₂ := by rw [hc₂]; positivity
  have har : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  refine ⟨c₂ / (1024 * (6 * (a:ℝ)^3)), div_pos hc₂p (by positivity),
    max (max (grid a n₀) (grid a 0)) 16, fun C N hN => ?_⟩
  have hNa : grid a n₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNb : grid a 0 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hNc : 16 ≤ N := le_trans (le_max_right _ _) hN
  have H := assemble_min (fun _ => a) (cutoff_two b) C (fun n => grid_succ_le_fixed a n) hcond
    hNa hNb
  refine tradeoff_mono H ?_
  have hconv := cutoff_conversion b hNb
  have hpos : 0 < (a : ℝ)^3 * (bits (level (fun _ => a) N) : ℝ)^(5/2:ℝ) := by positivity
  have hl := logpow_pos hNc
  rw [div_div, div_le_div_iff₀ (by positivity) (by rw [mul_assoc]; exact mul_pos (by norm_num) hpos)]
  nlinarith

/-- **Theorem D.2 (explicit part), polytopes.** -/
theorem cutoff_exact {b : ℝ} (hb1 : 1 ≤ b) (hb : b < 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (C : ∀ n, Choice (cutoffRatio b) n), ∀ N ≥ N₀,
      exactSize (cutoffMatroid b C N) (c / (log N)^(5/2:ℝ)) := by
  obtain ⟨c, hc, N₀, h⟩ := cutoff_max hb1 hb
  exact ⟨c, hc, N₀, fun C N hN => (h C N hN).exactSize hb1⟩

/-- **Theorem D.2 (explicit part), minimum cost** for factors `1 ≤ α ≤ C N^{a₀}`, `a₀ < 2/3`. -/
theorem cutoff_min_growing (b : ℝ) {C a₀ : ℝ} (hC : 1 ≤ C) (ha : a₀ < 2/3) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ (Ch : ∀ n, Choice (cutoffRatio b) n), ∀ N ≥ N₀,
      ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (α : ℝ),
        1 ≤ α → α ≤ C * (N:ℝ)^a₀ →
        (MinLP (cutoffMatroid b Ch N) P R α →
          exp (c' * (N:ℝ)^(1 - 3/2*a₀) / (log N)^(5/2:ℝ)) ≤ Fintype.card R) ∧
        (MinSDP (cutoffMatroid b Ch N) P R α →
          exp (c' * (N:ℝ)^(1 - 3/2*a₀) / (log N)^(5/2:ℝ)) ≤ Fintype.card R) := by
  obtain ⟨c, hc, N₁, H⟩ := cutoff_min b
  have hℓ : ∀ N : ℕ, N ≥ 16 → 0 < (log (N:ℝ))^(5/2:ℝ) ∧ (log (N:ℝ))^(5/2:ℝ) ≤ (log (N:ℝ))^(11/2:ℝ) := by
    intro N hN
    have hl := log_gt_one N (loglog_ge hN)
    exact ⟨logpow_pos hN, Real.rpow_le_rpow_of_exponent_le hl.le (by norm_num)⟩
  obtain ⟨c', hc', N₀, G⟩ := growing_of_tradeoff (fun N => (log N)^(5/2:ℝ)) hℓ hc hC ha N₁
  exact ⟨c', hc', N₀, fun Ch => G (cutoffMatroid b Ch) (H Ch)⟩

end Family
end HighRate
