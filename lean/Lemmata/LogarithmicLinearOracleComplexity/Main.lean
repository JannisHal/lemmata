module

public import Lemmata.LogarithmicLinearOracleComplexity.Oracles
public import Lemmata.LogarithmicLinearOracleComplexity.Existence
public import Lemmata.LogarithmicLinearOracleComplexity.Rates
public import Lemmata.LogarithmicLinearOracleComplexity.EnclosingBall
public import Lemmata.LogarithmicLinearOracleComplexity.Invariants
public import Lemmata.LogarithmicLinearOracleComplexity.Fresh
public import Lemmata.LogarithmicLinearOracleComplexity.Location
public import Lemmata.LogarithmicLinearOracleComplexity.Grunbaum

@[expose] public section
noncomputable section
open Real Module Set MeasureTheory
open scoped RealInnerProductSpace

-- DOCS_BEGIN_MAIN
namespace Lemmata.LogarithmicLinearOracleComplexity.Ell.Input
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (b : Input E) {ε : ℝ}

/-- The two actual return branches, including the generalized eigenvector,
backward weights and the closed-form residual. -/
theorem enclosingBall (he : 0 < ε) (hlt : ε < b.D*b.G) :
    (let T := budget (finrank ℝ E) b.D b.G ε
    (∃ i < T, b.live i ∧ b.normal (b.boxes i) = 0 ∧ (b.calls (i+1)).card ≤ T ∧
      b.atom (p (b.boxes i)) ∈ b.C ∧
      ∀ x ∈ b.C, b.f (b.atom (p (b.boxes i))) - b.f x ≤ 0) ∨
    (∃ live : b.live T, (∃ v, Box.LeastEigen (b.boxes 0) (b.boxes T) v) ∧
      ∀ v, Box.LeastEigen (b.boxes 0) (b.boxes T) v →
      let a := b.flight live
      let w := weights a ((b.boxes T).normalized v)
      (b.calls T).card ≤ T ∧ (∀ i < T, 0 ≤ w i) ∧ a.cuts.mass w = 1 ∧
      a.cuts.mix w ∈ b.C ∧ (∀ x ∈ b.C, b.f (a.cuts.mix w) - b.f x ≤ a.residual w) ∧
      a.residual w ≤ ε)) := by
  intro T
  have : Nontrivial (Joint E) :=
    Module.finrank_pos_iff.mp (by rw [dimension]; exact Nat.mul_pos (by decide) b.dim)
  rcases b.forward T with h|h
  · exact .inl h
  · exact .inr ⟨h,Box.eigenExists _ _,fun _ hv => b.full he hlt rfl h hv.shortest⟩
end Lemmata.LogarithmicLinearOracleComplexity.Ell.Input

namespace Lemmata.LogarithmicLinearOracleComplexity.PDL
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {C : Set E} {f : E → ℝ} {x : E} {D G ε : ℝ}
  (hd : 0 < finrank ℝ E) (hD : 0 < D) (hG : 0 < G)
  (hk : IsCompact C) (hc : Convex ℝ C) (hx : x ∈ C)
  (hdiam : ∀ a ∈ C, ‖x-a‖ ≤ D)
  (oracle : ∀ a ∈ C, ∃ g, Supports f C a g ∧ ‖g‖ ≤ G)

/-- Chapter 3 with β = 1/e. The only mathematical inputs beyond the
space are the problem data, the bounded first-order oracle and tolerance.
The construction also applies to the relaxed archive test. -/
theorem feasibleQueriesOfGrunbaum (he : 0 < ε) (hlt : ε < D*G) (relaxed : Bool := false) :
    (let d := finrank ℝ E
    let params := centroidParameters d hd relaxed
    let b := centroidData hd hD hG hk hc hx hdiam oracle volume relaxed
    ∃ r l F N, Run b ε r l F N ∧
    (∃ g, (l.best,g) ∈ l.h.eval) ∧ l.best ∈ C ∧
    l.best ∈ convexHull ℝ (insert x (Prod.snd '' l.h.lmo)) ∧
    (∀ a ∈ C, f l.best - f a ≤ l.gap) ∧ l.gap ≤ ε ∧
    (F:ℝ) ≤ params.foConst*d*log (2*d*D*G/ε) ∧
    (N:ℝ) ≤ params.lmoConst*d^2*log (2*d)*log (2*d*D*G/ε)) :=
  feasibleQueries (centroidData hd hD hG hk hc hx hdiam oracle volume relaxed) he hlt
end Lemmata.LogarithmicLinearOracleComplexity.PDL
-- DOCS_END_MAIN
