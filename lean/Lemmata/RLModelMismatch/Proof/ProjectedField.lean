module

public import Lemmata.RLModelMismatch.Defs

@[expose] public section

namespace Lemmata.RLModelMismatch

/- Compatibility names; the general results are proved in `Lemmata.RL`. -/
export Lemmata.RL (NearestMap nearest_exists projectedQuotient feasibleCone feasibleCone_convex
  feasible_ray projected_velocity projected_stationary)

end Lemmata.RLModelMismatch
