module

public import Lemmata.RLModelMismatch.Proof.FiniteSampling

@[expose] public section

namespace Lemmata.RLModelMismatch

/- Compatibility names; the general results are proved in `Lemmata.RL`. -/
export Lemmata.RL (rowPMF productLaw pastDraws product_sampling productLaw_probability)
namespace RobbinsMonro
export Lemmata.RL.RobbinsMonro (harmonic)
end RobbinsMonro

end Lemmata.RLModelMismatch
