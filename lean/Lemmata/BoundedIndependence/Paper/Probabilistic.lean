module

public import Lemmata.BoundedIndependence.HighRate.FactorTwo
public import Lemmata.BoundedIndependence.HighRate.Indep
public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Joint
public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Extensions
public import Mathlib

/-!
# Theorem D.2 of the main paper, the probabilistic part

Without the efficient-oracle requirement the matroids of `SplitMatroid.simultaneous` are chosen
once for a fixed cutoff `b < 2`. On them, maximum-weight bases and independent sets need linear
and semidefinite formulations of size `exp(c N)` at every factor up to `b`, the base and
independence polytopes need `exp(c N)` in every exact extension, a linear program with `2N + 1`
inequalities works at factor two for all nonnegative weights, and zero-one minimum costs need
`exp(c' N^{1 - 3a/2})` at factors up to `K N^a`, in particular `exp(Ω(N))` at every fixed factor.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid
open Real (exp)

namespace Paper

/-- **Theorem D.2, probabilistic part.** -/
theorem probabilistic_cutoff {b : ℝ} (hb1 : 1 ≤ b) (hb : b < 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∃ M : (N : ℕ) → Matroid (Fin N),
      (∀ N : ℕ, N₀ ≤ N →
        Tower.Bounds b c (M N) ∧
        (∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (α : ℝ), 1 ≤ α → α ≤ b →
          (HighRate.IndepLP (M N) P R α → exp (c * N) ≤ Fintype.card R) ∧
          (HighRate.IndepSDP (M N) P R α → exp (c * N) ≤ Fintype.card R)) ∧
        exactSize (M N) c ∧
        (Fintype.card (HighRate.BoxRows (Fin N)) = 2 * N + 1 ∧ ∃ m : ℕ,
          (∀ I : Finset (Fin N), (M N).Indep ↑I →
            FixedHost.Rank.Feasible (HighRate.boxCard m) (FixedHost.Rank.SplitMatroid.point I)) ∧
          (∀ (w : Fin N → ℝ) (I : Finset (Fin N)),
            ∑ i, w i * FixedHost.Rank.SplitMatroid.point I i = ∑ i ∈ I, w i) ∧
          ∀ (w : Fin N → ℝ), (∀ i, 0 ≤ w i) → ∀ p : Fin N → ℝ,
            FixedHost.Rank.Feasible (HighRate.boxCard m) p →
            ∃ B : Finset (Fin N), (M N).IsBase ↑B ∧ ∑ i, w i * p i ≤ 2 * ∑ i ∈ B, w i)) ∧
      ∀ K a : ℝ, 0 < K → a < 2/3 →
        ∃ c' : ℝ, 0 < c' ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
          ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (α : ℝ),
            1 ≤ α → α ≤ K*(N:ℝ)^a →
            (MinLP (M N) P R α → exp (c'*(N:ℝ)^FixedHost.Rank.nearDegree a) ≤ Fintype.card R) ∧
            (MinSDP (M N) P R α → exp (c'*(N:ℝ)^FixedHost.Rank.nearDegree a) ≤ Fintype.card R) := by
  obtain ⟨c, hc, N₀, M, hB, hmin⟩ := simultaneous hb
  refine ⟨c, hc, N₀, M, fun N hN => ⟨hB N hN, fun P R _ _ _ α hα hαb =>
    HighRate.bounds_indep (hB N hN) P R α hα hαb, (hB N hN).exactSize hb1, ?_⟩, hmin⟩
  have := HighRate.uniform_factor_two (hB N hN).2.1
  simpa [Fintype.card_fin] using this

end Paper

end Lemmata.BoundedIndependence
