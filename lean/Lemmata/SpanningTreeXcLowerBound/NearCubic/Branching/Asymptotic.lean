module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Branching.Cost

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
The asymptotic statement for exact nonnegative products on the native
branching submatrix. No auxiliary numerical estimates are hypotheses.
-/
namespace BranchingScale
open Real Filter Finset BranchingFinite BranchingTree
open scoped Classical
noncomputable section

variable {n s k r h : ℕ} {L l : ℝ} {V : Type} [Fintype V]

def Scale.full (c : Scale n s k L l) (hr : (r:ℝ) ≤ target n L) (hh : 3*n ≤ 4*h)
    (hu : h ≤ n) : Budget n h r s k where
  pool := c.poolParameters hr hh hu
  q := moment L
  w := w k
  τ := noise n
  kpos := c.kpos
  fits := c.fits
  qpos := c.moment_pos
  wpos := c.wp
  wle := c.wle
  wsmall := c.wsmall
  precise := c.accurate
  moment := c.moment_ok
  crit := c.crit
  size := c.size
  cost := c.expense_lt hr
  masspos := c.masspos
  ratio := c.ratio
  err := c.additive (c.rank_le hr)

lemma Scale.obstruction (c : Scale n s k L l) (hV : Fintype.card V = n)
    (H : Finset V) (hh : 3*n ≤ 4*H.card) (rep : Represents H s k r) :
    target n L < r := by
  subst n
  by_contra! hr
  exact lower H (c.full hr hh (card_le_univ H)) rep

/-- On any parent ground V of n labels and any comparison ground H with
at least three quarters of those labels, every exact nonnegative product
factorization of this one layer, with all labeled branching columns on V,
has more than n^3 / (log n)^17 products, for all sufficiently large n. -/
theorem eventual_obstruction : ∀ᶠ n : ℕ in atTop, ∀ (V : Type) [Fintype V],
    Fintype.card V = n → ∀ H : Finset V, 3*n ≤ 4*H.card → ∀ r : ℕ,
    Represents H (layerSize n) (branches n) r → (n:ℝ)^3 / (log n)^17 < r := by
  filter_upwards [eventually_scale] with n c
  intro V _ hV H hh r rep
  exact c.obstruction hV H hh rep

/-- A version with only explicit factors and the full size-s layer, on
the standard ground Fin n. There are no symmetry conditions. -/
theorem all_labels : ∀ᶠ n : ℕ in atTop, ∀ (r : ℕ)
    (u : Fin r → Finset (Fin n) → ℝ) (v : Fin r → Tree (Fin n) (branches n) → ℝ),
    (∀ j S, 0 ≤ u j S) → (∀ j T, 0 ≤ v j T) →
    (∀ S : Finset (Fin n), S.card = layerSize n → ∀ T,
      entry T S = ∑ j, u j S * v j T) →
    (n:ℝ)^3 / (log n)^17 < r := by
  filter_upwards [eventual_obstruction] with n h
  intro r u v hu hv he
  refine h (Fin n) (Fintype.card_fin _) univ (by simp; omega) r
    ⟨u,v,fun j S _ => hu j S,hv,?_⟩
  intro S hS
  exact he S (mem_powersetCard.mp hS).2

end
end BranchingScale

end Lemmata.SpanningTreeXcLowerBound
