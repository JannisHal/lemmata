module

public import Lemmata.BoundedIndependence.Method.Printed
public import Lemmata.BoundedIndependence.Method.Chosen
public import Lemmata.BoundedIndependence.Method.Blocks
public import Lemmata.BoundedIndependence.Method.Cones
public import Lemmata.BoundedIndependence.Method.BlockRank
public import Lemmata.BoundedIndependence.Method.Seed
public import Lemmata.BoundedIndependence.Method.Tours
public import Lemmata.BoundedIndependence.HighRate.Main
public import Lemmata.BoundedIndependence.HighRate.Strings
public import Lemmata.BoundedIndependence.HighRate.Alphabet
public import Lemmata.BoundedIndependence.HighRate.FactorTwo
public import Lemmata.BoundedIndependence.HighRate.Greedy
public import Lemmata.BoundedIndependence.HighRate.Representability
public import Lemmata.BoundedIndependence.CSP.Bounds
public import Lemmata.BoundedIndependence.CSP.Guarantees
public import Lemmata.BoundedIndependence.CSP.SetCover
public import Lemmata.BoundedIndependence.CSP.Thresholds
public import Lemmata.BoundedIndependence.Stable.Consequences
public import Lemmata.BoundedIndependence.Stable.Knapsack
public import Lemmata.BoundedIndependence.Stable.Subdivision
public import Lemmata.BoundedIndependence.LPPCP

/-!
# Exponential lower bounds via bounded independence, and gap amplification

The entry point of the formalization of the two papers by Nico Pelleriti and Sebastian Pokutta.
The results on the pages are bound to declarations of the modules imported here; the module
`Method` holds the technique, `FixedHost`, `HighRate`, `CSP` and `Stable` the sources and the
applications, and `LPPCP` the companion paper on gap amplification.
-/

@[expose] public section

namespace Lemmata.BoundedIndependence
open FixedHost FixedHost.Rank

-- DOCS_BEGIN_MAIN
/-- **Lemma 5.1.** If the sparse system `S` (equation `i` reads the variables `S i`) is
independent through `t`, then for uniform `y` the string `b + Ay` is `t`-wise uniform for every
fixed `b`; the case `b = 0` is the string `Ay` itself. -/
theorem linear_maps {I V : Type} [DecidableEq V] [Fintype V] {S : I → Finset V} {t : ℕ}
    (ht : IndependentTo S t) (b : Cube I) : UniformTo (translate S b) t :=
  translate_uniform ht b
-- DOCS_END_MAIN

end Lemmata.BoundedIndependence
