module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Images
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Read the same bounds directly as extension-complexity inequalities.
At α = 1 the maximum-weight statement includes every convex set
between the base and independent-set polytopes.
-/
open Power
variable {P R : Type} [AddCommGroup P] [Module ℝ P] [Fintype R]
    {N : ℕ} {M : Matroid (Fin N)} {b c α : ℝ} (π : P →ᵃ[ℝ] (Fin N → ℝ))

theorem Tower.Bounds.projects (h : Tower.Bounds b c M) (ha : 1 ≤ α) (hab : α ≤ b) :
    (∀ H : R → Form P, MaxImage M (π '' {p | Feasible H p}) α →
      exp (c*N) ≤ Fintype.card R) ∧
    (∀ L : PSD.Pencil P R, MaxImage M (π '' {p | L.ok p}) α →
      exp (c*N) ≤ Fintype.card R) := by
  obtain ⟨hL,hS⟩ := h.2.2.2.2.2 P R α ha hab
  constructor
  · intro H hi
    obtain ⟨D⟩ := hi.model π (zero_le_one.trans ha)
    exact hL ⟨H,D⟩
  · intro L hi
    obtain ⟨D⟩ := hi.model π (zero_le_one.trans ha)
    exact hS ⟨L,D⟩

theorem Tradeoff.projects (h : Tradeoff c N M) (ha : 1 ≤ α) :
    (∀ H : R → Form P, MinImage M (π '' {p | Feasible H p}) α →
      target c N α ≤ prefactor (Fintype.card R) α) ∧
    (∀ L : PSD.Pencil P R, MinImage M (π '' {p | L.ok p}) α →
      target c N α ≤ prefactor (Fintype.card R) α) := by
  obtain ⟨hL,hS⟩ := h P R α ha
  constructor
  · intro H hi
    obtain ⟨D⟩ := hi.model π
    exact hL ⟨H,D⟩
  · intro L hi
    obtain ⟨D⟩ := hi.model π
    exact hS ⟨L,D⟩

def exactSize (M : Matroid (Fin N)) (c : ℝ) : Prop :=
  ∀ (S : Set (Fin N → ℝ)), baseHull M ⊆ S → S ⊆ independentHull M →
  ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (π : P →ᵃ[ℝ] (Fin N → ℝ)),
    (∀ H : R → Form P, π '' {p | Feasible H p} = S → exp (c*N) ≤ Fintype.card R) ∧
    (∀ L : PSD.Pencil P R, π '' {p | L.ok p} = S → exp (c*N) ≤ Fintype.card R)

theorem Tower.Bounds.exactSize (h : Tower.Bounds b c M) (hb : 1 ≤ b) :
    SplitMatroid.exactSize M c := by
  intro S hB hI P R _ _ _ f
  obtain ⟨hL,hS⟩ := h.projects (R := R) f le_rfl hb
  exact ⟨fun H he => hL H (he.symm ▸ between hB hI),
    fun L he => hS L (he.symm ▸ between hB hI)⟩

theorem exact_extensions :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ M : Matroid (Fin N), M.E = Set.univ ∧ UniformCaps M ∧ exactSize M c := by
  obtain ⟨c,_,hc,_,N₀,h⟩ := joint (b := 1) (by norm_num)
  refine ⟨c,hc,N₀,?_⟩
  intro N hN
  obtain ⟨M,hM,_⟩ := h N hN
  exact ⟨M,hM.1,hM.2.1,hM.exactSize le_rfl⟩

end FixedHost.Rank.SplitMatroid
