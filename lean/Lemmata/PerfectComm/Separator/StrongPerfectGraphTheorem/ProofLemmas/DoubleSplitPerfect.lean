-- Adapted from https://github.com/mahdi-jfri/StrongPerfectGraphTheorem.git at f81220fa3d8ebf987d44ab452f3abadb13c0ac2d (Apache-2.0; see LICENSE).
-- Changed namespace, Mathlib compatibility and style linter settings.
module

public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.BasicClasses
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.ColoringCliqueSandwich
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.DoubleSplitNoActiveColorClique
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.DoubleSplitUniversalColorClique
public import Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas.DoubleSplitSafeColorClique

set_option linter.deprecated false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedSectionVars false
set_option linter.unreachableTactic false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
set_option linter.unnecessarySeqFocus false
set_option linter.tacticAnalysis.introMerge false
set_option linter.overlappingInstances false
set_option linter.tacticAnalysis.rwaSuggestion false
set_option linter.dupNamespace false

@[expose] public section

set_option autoImplicit false

namespace Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas

/-- Every finite double split graph is perfect. -/
theorem DoubleSplitPerfect
    {W : Type*} [Fintype W] [DecidableEq W]
    (K : SimpleGraph W)
    (hK : Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.BasicClasses.SPGT.IsDoubleSplitGraph K) :
    Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.Types.Core.SPGT.IsPerfect K := by
  classical
  rcases hK with ⟨m, n, a, b, c, d, hm, hn, hbij, hab, hcd, hleft, hright, hcross⟩
  intro X
  letI : DecidablePred (fun j : Fin n => c j ∈ X ∨ d j ∈ X) := Classical.decPred _
  let J : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => c j ∈ X ∨ d j ∈ X)
  have hmem_J : ∀ j : Fin n, j ∈ J ↔ c j ∈ X ∨ d j ∈ X := by
    intro j
    simp [J]
  by_cases hJ : J = ∅
  · obtain ⟨k, hcolor, hclique⟩ :=
      DoubleSplitNoActiveColorClique K m n a b c d hm hn hbij hab hcd hleft hright hcross X (by
        apply Finset.not_nonempty_iff_eq_empty.mp
        rintro ⟨j, hj⟩
        have hjJ : j ∈ J := (hmem_J j).2 (by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj)
        rw [hJ] at hjJ
        simp at hjJ)
    exact ColoringCliqueSandwich (K.induce X) k hcolor hclique
  · have hJne : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr hJ
    by_cases hUniversal : ∃ z : W,
        z ∈ X ∧ (∃ i : Fin m, z = a i ∨ z = b i) ∧
          ∀ j : Fin n, j ∈ J →
            ∃ y : W, y ∈ X ∧ (y = c j ∨ y = d j) ∧ K.Adj z y
    · obtain ⟨hcolor, hclique⟩ :=
        DoubleSplitUniversalColorClique K m n a b c d hm hn hbij hab hcd hleft hright hcross X
          (by
            rcases hJne with ⟨j, hj⟩
            refine ⟨j, ?_⟩
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (hmem_J j).1 hj)
          (by
            rcases hUniversal with ⟨z, hzX, hzleft, hzall⟩
            refine ⟨z, hzX, hzleft, ?_⟩
            intro j hj
            apply hzall j
            exact (hmem_J j).2 (by
              simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hj))
      exact ColoringCliqueSandwich (K.induce X) _ hcolor hclique
    · obtain ⟨hcolor, hclique⟩ :=
        DoubleSplitSafeColorClique K m n a b c d hm hn hbij hab hcd hleft hright hcross X
          (by
            rcases hJne with ⟨j, hj⟩
            refine ⟨j, ?_⟩
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (hmem_J j).1 hj)
          (by
            intro hsafe
            apply hUniversal
            rcases hsafe with ⟨z, hzX, hzleft, hzall⟩
            refine ⟨z, hzX, hzleft, ?_⟩
            intro j hj
            apply hzall j
            simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (hmem_J j).1 hj)
      exact ColoringCliqueSandwich (K.induce X) _ hcolor hclique

end Lemmata.PerfectComm.Separator.StrongPerfectGraphTheorem.ProofLemmas
