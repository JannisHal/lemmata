module

public import Lemmata.RLModelMismatch.Proof.Independent

@[expose] public section

namespace Lemmata.RLModelMismatch

/- Compatibility names; the general results are proved in `Lemmata.RL`. -/
export Lemmata.RL (Process)
namespace Process
export Lemmata.RL.Process (Draws path path_adapted path_integrable abs_mean_le path_centered next_integral
  payoff discounted_cost performance_difference payoff_comparison)
end Process

end Lemmata.RLModelMismatch
