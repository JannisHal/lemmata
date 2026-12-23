# Provenance of the vendored Lean proofs

The eight Lean source files in this directory prove the centroid halfspace inequality needed by PDL. The source-file copyright headers and upstream [Apache-2.0 license](LICENSE) and [notice](NOTICE.md) are retained. The entry's license applies to the original contribution; these adapted third-party sources retain their Apache-2.0 license.

| Files | Upstream source |
| --- | --- |
| `Grunbaum/{Definitions,ProbabilityCore,TruncationConcavity,FinalBridge,Main}.lean` | Copyright 2026 OpenAI. [Feige – Grünbaum](https://github.com/pengzhang91/Feige/tree/19c61d6cb556d1e967dbb0ada9f293c290837867/Grunbaum), commit `19c61d6cb556d1e967dbb0ada9f293c290837867`. |
| `LeanPool/Isoperimetric/{Basic,PrekopaLeindler,BrunnMinkowski}.lean` | Copyright 2026 Jonathan Ho. [Feige – LeanPool](https://github.com/pengzhang91/Feige/tree/19c61d6cb556d1e967dbb0ada9f293c290837867/LeanPool/Isoperimetric), same commit. According to the upstream notice, copied from [LeanPool](https://github.com/Vilin97/lean-pool/tree/1bd76c49ce846f98a75d9a010799998666d168be/LeanPool/Isoperimetric), commit `1bd76c49ce846f98a75d9a010799998666d168be`. |

Feige's 1/e Conjecture in Lean is a project by Guanyang Wang, Peng Zhang and contributors. This entry uses only the geometric centroid theorem and its supporting results. The mathematical theorem is due to Branko Grünbaum, *Partitions of mass-distributions and of convex bodies by hyperplanes*, Pacific Journal of Mathematics 10 (1960), 1257–1261.

## Local modifications

- Use Lean's module system with public imports; relocate imports and declarations under `Lemmata.LogarithmicLinearOracleComplexity` to comply with the archive's namespace policy.
- Adapt from Lean/Mathlib 4.31.0 to 4.35.0. In `ProbabilityCore.lean` and `Main.lean`, replace the former `NoAtoms` name by `NullSingletonClass`. In `Main.lean`, update an obsolete import, local instances and the proof concerning the pushforward of a probability measure.
- In `PrekopaLeindler.lean`, use `ae_restrict_mem` for the open unit interval. The measurability and set-predicate names in this file and `ProbabilityCore.lean` are updated.

The application to PDL in `../Grunbaum.lean` is original to the contribution. The vendored modules are built and audited by the same Lemmata pipeline as the rest of the entry.
