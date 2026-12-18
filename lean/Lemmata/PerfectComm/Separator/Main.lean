module

public import Lemmata.PerfectComm.Separator.Paper
public import Lemmata.PerfectComm.Separator.Bridge

/-! The two quantitative results in the separator section. -/
@[expose] public noncomputable section
namespace Lemmata.PerfectComm.Separator
variable {V : Type} [Finite V] {G : SimpleGraph V}

theorem Fits.berge {A : Type} [Finite A] {s : Survey G A} {B : Set A}
    {F : SimpleGraph (V ⊕ B)} (f : Fits s B F) (perf : Perfect G) :
    OddHoleFree F ∧ OddHoleFree Fᶜ := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite B
  have vol := (extension_principle perf f).volume
  exact ⟨vol.odd,vol.dual.odd⟩

/-- The probability law is on whole pairs, not necessarily a product of the two marginals. -/
theorem perfect_mass (hn : 2 ≤ Nat.card V) (perf : Perfect G)
    {Ω : Type} [Fintype Ω] (μ : Fast.Law Ω) (q : Ω → Input G) :
    ∃ C, 9 / (8 * (Nat.card V:ℝ)^12) < μ.pr {w | Sep (q w) C} :=
  Fast.mass extension_principle perf hn μ q

theorem perfect_separator (hn : 2 ≤ Nat.card V) (perf : Perfect G) :
    ∃ F, F.ncard ≤ Nat.card V ^ 13 ∧ SeparatorOf G F :=
  Fast.separator extension_principle perf hn

/-- A single family of at most n^13 cuts separates every disjoint clique–stable-set
pair of a perfect graph on n ≥ 2 vertices. Neither shore has to be nonempty. -/
theorem polynomial_separator (hn : 2 ≤ Nat.card V)
    (perf : ∀ X : Set V, (G.induce X).chromaticNumber = (G.induce X).cliqueNum) :
    ∃ F : Set (Set V), F.ncard ≤ Nat.card V ^ 13 ∧
      ∀ K S : Set V, G.IsClique K → G.IsIndepSet S → Disjoint K S →
        ∃ C ∈ F, K ⊆ C ∧ Disjoint S C := by
  obtain ⟨F,bd,covers⟩ := perfect_separator hn (perfect_of_chromatic perf)
  refine ⟨F,bd,?_⟩
  intro K S clique stable disj
  let p : Input G := ⟨K,S,clique,fun _ hx _ hy e => stable hx hy e.ne e,
    fun _ hx hy => Set.disjoint_left.mp disj hx hy⟩
  obtain ⟨C,hC,yes,no⟩ := covers p
  exact ⟨C,hC,yes,Set.disjoint_left.mpr fun x => no x⟩

end Lemmata.PerfectComm.Separator
