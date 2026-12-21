module

public import Lemmata.RLModelMismatch.Proof.AsyncPath
public import Lemmata.RLModelMismatch.Proof.FiniteSampling

@[expose] public section

namespace Lemmata.RLModelMismatch

/- Compatibility names; the general results are proved in `Lemmata.RL`. -/
export Lemmata.RL (VisitSampling visits visitStep visit_sum)
namespace FiniteOracle
export Lemmata.RL.FiniteOracle (visitRun visitScale visit_bounds visit_statistic ae_visit_limit)
end FiniteOracle

end Lemmata.RLModelMismatch
