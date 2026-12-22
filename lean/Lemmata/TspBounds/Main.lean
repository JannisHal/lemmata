module

public import Lemmata.TspBounds.Binary
public import Lemmata.TspBounds.Diamond.Transfer
public import Lemmata.TspBounds.Families
public import Lemmata.TspBounds.Reprice

/-! Exponential lower bounds for common formulations of the traveling salesman
problem. The statements use the archive's `fcLP` and `fcSDP`, not an auxiliary
rank model. See `Statement` and `GraphStatement` for their quantifiers. -/

public section

namespace Lemmata.TspBounds

-- DOCS_BEGIN_MAIN
/-- Factor 1.008994 already on binary metrics with at most four unit neighbors. -/
theorem sparse_metric : BinaryBound := Binary.bound

/-- The host can be fixed before choosing the symmetric pairwise price rules. -/
theorem repricing : RobustBound := Rule.robust

/-- Factors 1.005995 and 1.003597, for full distances and every cap at least two. -/
theorem graphic : GraphicBound := Rule.metric_cases repricing

/-- One exponent, one threshold and finite nonempty witnesses in all four cases. -/
theorem four_bounds : FiniteBounds 11 1.008994 1.008994 1.005995 1.003597 :=
  collect sparse_metric graphic

/-- Diamond replacement: cubicity, bridgelessness preservation, closed
spanning walks in both directions and bounds on the permutation optima. -/
theorem diamond_replacement : Diamond.Reduction := Diamond.transfer

/-- Exact limiting ratio and strict separation with two-sided error.
This is arithmetic, not a proof of NP-hardness. -/
theorem diamond_threshold : Diamond.Threshold := Diamond.threshold
-- DOCS_END_MAIN

end Lemmata.TspBounds
