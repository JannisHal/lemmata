module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Statement

@[expose] public section

/-! Statements for the refinement of the numerical bound to three logarithms. The threshold
`log log n ≥ 500000` is very large; the explicit form makes all estimates finite. -/
namespace Lemmata.SpanningTreeXcLowerBound
open Lemmata.SpanningTreeMinSplit Lemmata.ExtendedFormulations
open scoped Classical
noncomputable section

/-- The first integer strictly greater than `n³/(10^430 (log n)³)`. -/
def threeLogBound (n : ℕ) : ℕ :=
  ⌊(n : ℝ)^3 / (10^430 * (Real.log n)^3)⌋₊ + 1

/-- The integer bound on extension complexity and the strict inequality for every extension. -/
def ThreeLogXc : Prop :=
  ∀ n : ℕ, 0 < n → 500000 ≤ Real.log (Real.log n) →
    (threeLogBound n : ℕ∞) ≤ xc (spanningTreePolytope (Fin n)) ∧
    ∀ r : ℕ, HasExtension (spanningTreePolytope (Fin n)) r →
      (n : ℝ)^3 / (10^430 * (Real.log n)^3) < r

/-- The same in ordinary off-diagonal coordinates with explicit real matrices. -/
def ThreeLogMatrix : Prop :=
  ∀ n : ℕ, 0 < n → 500000 ≤ Real.log (Real.log n) →
    let Eₙ := {e : Sym2 (Fin n) // ¬ e.IsDiag}
    ∀ (r d q : ℕ) (A : Fin r → Fin d → ℝ) (b : Fin r → ℝ)
      (E : Fin q → Fin d → ℝ) (h : Fin q → ℝ) (P : Fin d → Eₙ → ℝ) (t : Eₙ → ℝ),
      (fun y : Fin d → ℝ => (∑ j, y j • P j) + t) ''
        {y | (∀ i, (∑ j, y j * A i j) ≤ b i) ∧ (∀ i, (∑ j, y j * E i j) = h i)} =
        convexHull ℝ ((fun (G : SimpleGraph (Fin n)) (e : Eₙ) =>
          if e.val ∈ G.edgeSet then (1:ℝ) else 0) '' {G | G.IsTree}) →
      (n : ℝ)^3 / (10^430 * (Real.log n)^3) < r

/-- The bound `Ω(n³/(log n)³)` for all sufficiently large `n`. -/
def ThreeLogAsymptotic : Prop :=
  ∀ᶠ n : ℕ in Filter.atTop, ∀ r : ℕ, HasExtension (spanningTreePolytope (Fin n)) r →
    (n : ℝ)^3 / (10^430 * (Real.log n)^3) < r

/-- One row size after deleting every row tight on one of `m` given trees. -/
def ThreeLogResidual : Prop :=
  ∀ n s : ℕ, 0 < n → 500000 ≤ Real.log (Real.log n) → n ≤ 16*s → 8*s ≤ n →
    ∀ m : ℕ, 4*m ≤ s → ∀ A : Fin m → Tree n,
      (threeLogBound n : ℕ∞) ≤ nonnegativeRank
        (fun (S : {S : Finset (Fin n) // S.card = s ∧ ∀ i, subtourSlack (A i) S ≠ 0})
          (T : Tree n) => subtourSlack T S.val)

/-- On every such row size, nonnegative rank and the self-scaled bound of the same matrix. -/
def ThreeLogLayer : Prop :=
  ∀ n s : ℕ, 0 < n → 500000 ≤ Real.log (Real.log n) → n ≤ 16*s → 8*s ≤ n →
    (threeLogBound n : ℕ∞) ≤ nonnegativeRank (layerMatrix n s) ∧
    selfScaledBound (layerMatrix n s) ≤ ENNReal.ofReal (Real.exp 1 * n * ((n:ℝ)-1))

/-- Transfer to a connected host with a `K_t` minor. -/
def ThreeLogCliqueMinor : Prop :=
  ∀ {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ}, 0 < t → 500000 ≤ Real.log (Real.log t) →
    G.Connected → HasMinor G (⊤ : SimpleGraph (Fin t)) →
    (threeLogBound t : ℕ∞) ≤ xc (graphTreePolytope G)

/-- The two explicit sparse families. -/
def ThreeLogSparse : Prop :=
  ∀ k : ℕ, 0 < k → 500000 ≤ Real.log (Real.log k) →
    (threeLogBound k : ℕ∞) ≤ xc (graphTreePolytope (crossbar k)) ∧
    (threeLogBound k : ℕ∞) ≤ xc (graphTreePolytope (subdividedClique k))

/-- A clique minor of order at least `b √N` in a host with `N` vertices. -/
def ThreeLogSqrtMinor : Prop :=
  ∀ b : ℝ, 0 < b → ∃ N₀ : ℕ, ∀ {V : Type} [Finite V] {G : SimpleGraph V} {t : ℕ},
    let N := Nat.card V
    N₀ ≤ N → b * Real.sqrt N ≤ t → G.Connected → HasMinor G (⊤ : SimpleGraph (Fin t)) →
    ((⌊b^3 * N * Real.sqrt N / (10^430 * (Real.log N)^3)⌋₊ + 1 : ℕ) : ℕ∞) ≤
      xc (graphTreePolytope G)

end
end Lemmata.SpanningTreeXcLowerBound
