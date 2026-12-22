module

public import Lemmata.TspBounds.Bounds.All
public import Lemmata.TspBounds.Diamond.Transfer
public import Lemmata.TspBounds.Reprice

/-! Exponential lower bounds for common formulations of the traveling salesman
problem. The statements use the archive's `fcLP` and `fcSDP`, not an auxiliary
rank model. See `Statement` and `GraphStatement` for their quantifiers. -/

public section

namespace Lemmata.TspBounds

-- DOCS_BEGIN_MAIN
/-- Integer metrics, sparse binary metrics and full distances in bridgeless
subcubic and cubic graphs. One exponent, one threshold, detour at most three. -/
theorem four_bounds : FiniteBounds 3 1.022088 1.008994 1.015855 1.010570 :=
  Listed.finite_bounds

/-- On the four full classes the real variable space can even be infinite dimensional. -/
theorem all_orders : Listed.AllOrders 1.022088 1.008994 1.015855 1.010570 :=
  Listed.four_bounds

/-- One family and selected Hamiltonian tours simultaneously for all discounts.
At full price these are the two unweighted graphic endpoints. -/
theorem hamiltonian :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      Hamilton.Graphic N false 0.015855 c ∧ (Even N → Hamilton.Graphic N true 0.010570 c) := by
  obtain ⟨A,hA⟩ := Filter.eventually_atTop.1 (Hamilton.graphic false)
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.1 (Hamilton.graphic true)
  refine ⟨Hamilton.rate,Hamilton.rate_pos,max A B,fun N hN => ?_⟩
  obtain ⟨ha,hb⟩ := max_le_iff.mp hN
  exact ⟨hA N ha (by simp),fun he => hB N hb (fun _ => he)⟩

/-- Factor 1.008994 already on binary metrics with at most four unit neighbors. -/
theorem sparse_metric : BinaryBound := Binary.bound

/-- The host can be fixed before choosing the symmetric pairwise price rules. -/
theorem repricing : RobustBound := Rule.robust

/-- Factors 1.005995 and 1.003597, for full distances and every cap at least two. -/
theorem graphic : GraphicBound := Rule.metric_cases repricing

/-- Diamond replacement: cubicity, bridgelessness preservation, closed
spanning walks in both directions and bounds on the permutation optima. -/
theorem diamond_replacement : Diamond.Reduction := Diamond.transfer

/-- Exact limiting ratio and strict separation with two-sided error.
This is arithmetic, not a proof of NP-hardness. -/
theorem diamond_threshold : Diamond.Threshold := Diamond.threshold
-- DOCS_END_MAIN

end Lemmata.TspBounds
