module

public import Lemmata.RLModelMismatch.Proof.FiniteSampling

@[expose] public section

namespace Lemmata.RLModelMismatch

/- Compatibility names; the general results are proved in `Lemmata.RL`. -/
export Lemmata.RL (drift_relaxation ae_affine_drift)
namespace RobbinsMonro
export Lemmata.RL.RobbinsMonro (div)
end RobbinsMonro

end Lemmata.RLModelMismatch
