module

public import Lemmata.ExtendedFormulations.Main
public import Lemmata.BoundedIndependence.LPPCP.Formulation

/-!
# Exact pullback (Lemma 3.1 of the companion paper)

The linear pullback along an exact reduction is `LPPCP.Formulation.pullback`. Here we add the
rank calculation for `S = P ∘ T(E) + R`, for nonnegative and for positive semidefinite rank, from
the Hadamard, submatrix and sum rules of the core library.
-/

@[expose] public section

namespace Lemmata.BoundedIndependence
open Lemmata.ExtendedFormulations
open scoped Matrix

namespace Paper

/-- **Lemma 3.1, rank calculation.** For `S = P ∘ T(E) + R`, with `∘` the entrywise product and
`T(E)` the columns of `T` selected by `E`,
`rank₊ S ≤ rank₊ P · rank₊ T + rank₊ R` and `rank_psd S ≤ rank_psd P · rank_psd T + rank_psd R`. -/
theorem rank_pullback {X Y Z : Type} (P : Matrix X Y ℝ) (T : Matrix X Z ℝ) (E : Y → Z)
    (R : Matrix X Y ℝ) :
    nonnegRank (P ⊙ T.submatrix id E + R) ≤ nonnegRank P * nonnegRank T + nonnegRank R ∧
      psdRank (P ⊙ T.submatrix id E + R) ≤ psdRank P * psdRank T + psdRank R := by
  have h1 := (rank_add (P ⊙ T.submatrix id E) R).1
  have h2 := nonnegRank_hadamard P (T.submatrix id E)
  have h3 := (rank_submatrix T id E).1
  have k1 := (psdRank_add (P ⊙ T.submatrix id E) R).1
  have k2 := psdRank_hadamard P (T.submatrix id E)
  have k3 := (psdRank_submatrix T id E).1
  refine ⟨h1.trans ?_, k1.trans ?_⟩
  · gcongr
    exact h2.trans (by gcongr)
  · gcongr
    exact k2.trans (by gcongr)

/-- **Lemma 3.1 (exact pullback).** If `a S_xy = b T_{x,E(y)} + N_xy + k` with `a > 0`, `b, k ≥ 0`
and a nonnegative factorization of `N` with `r` terms, then every common formulation of `T` with
inequalities `I` gives one of `S` with inequalities `I ⊕ J`, `|J| = r`; and for
`S = P ∘ T(E) + R` both ranks obey the product rule of `rank_pullback`. -/
theorem exact_pullback :
    (∀ {X Y Z I V J : Type} [Fintype J] [AddCommGroup V] [Module ℝ V]
      {S N : X → Y → ℝ} {T : X → Z → ℝ} (_P : LPPCP.Formulation T I V) (E : Y → Z)
      (_F : LPPCP.Factorization N J) {a b k : ℝ}, 0 < a → 0 ≤ b → 0 ≤ k →
      (∀ x y, a * S x y = b * T x (E y) + N x y + k) →
      Nonempty (LPPCP.Formulation S (I ⊕ J) (V × (J → ℝ)))) ∧
    (∀ {X Y Z : Type} (P : Matrix X Y ℝ) (T : Matrix X Z ℝ) (E : Y → Z) (R : Matrix X Y ℝ),
      nonnegRank (P ⊙ T.submatrix id E + R) ≤ nonnegRank P * nonnegRank T + nonnegRank R ∧
        psdRank (P ⊙ T.submatrix id E + R) ≤ psdRank P * psdRank T + psdRank R) :=
  ⟨fun P E F => fun ha hb hk he => P.pullback E F ha hb hk he, rank_pullback⟩

end Paper

end Lemmata.BoundedIndependence
