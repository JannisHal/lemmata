module

public import Lemmata.RLModelMismatch.Proof.Pathwise
public import Lemmata.RLModelMismatch.Proof.Martingale

@[expose] public section

namespace Lemmata.RLModelMismatch

/- Compatibility names; the general results are proved in `Lemmata.RL`. -/
export Lemmata.RL (RobbinsMonro RowSampling sample_centered_predictable FiniteOracle)
namespace FiniteOracle
export Lemmata.RL.FiniteOracle (history run scale history_run scale_next scale_bounds history_statistic
  ae_run_limit_equiv ae_run_limit)
end FiniteOracle
namespace RobbinsMonro
export Lemmata.RL.RobbinsMonro (tail)
end RobbinsMonro
namespace RowSampling
export Lemmata.RL.RowSampling (sample_centered)
end RowSampling

end Lemmata.RLModelMismatch
