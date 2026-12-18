module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Upper
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Place the LP inequalities on a diagonal and state the matching
threshold for both models on exactly the same sequence of matroids.
-/
variable {E P R : Type} [DecidableEq E] [AddCommGroup P] [Module ℝ P]
    [DecidableEq R] {M : Matroid E} {α : ℝ}

def diagonal (H : R → Form P) : PSD.Pencil P R where
  lin := {
    toFun p := Matrix.diagonal fun i => (H i).lin p
    map_add' := by
      intro p q
      simp only [map_add,Matrix.diagonal_add]
    map_smul' := by
      intro r p
      simp only [map_smul,RingHom.id_apply,← Matrix.diagonal_smul]
      rfl
  }
  base := Matrix.diagonal fun i => (H i).offset

lemma diagonal_ok (H : R → Form P) (p : P) :
    (diagonal H).ok p ↔ Feasible H p := by
  change (Matrix.diagonal (fun i => (H i).lin p) +
    Matrix.diagonal (fun i => (H i).offset)).PosSemidef ↔ _
  rw [Matrix.diagonal_add,Matrix.posSemidef_diagonal_iff]
  rfl

def BaseLP.toSDP (F : BaseLP M P R α) : BaseSDP M P R α where
  pencil := diagonal F.H
  data := {
    point := F.data.point
    price := F.data.price
    feasible := fun B hb => (diagonal_ok _ _).mpr (F.data.feasible B hb)
    exact_on := F.data.exact_on
    guarantee := fun W p hp => F.data.guarantee W p ((diagonal_ok _ _).mp hp)
  }

theorem sharp {b : ℝ} (hb : b < 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ M : Matroid (Fin N), M.E = Set.univ ∧ UniformCaps M ∧
        Fintype.card (Rows (Fin N)) = 2*N + 2 ∧
        Nonempty (BaseLP M (Fin N → ℝ) (Rows (Fin N)) 2) ∧
        Nonempty (BaseSDP M (Fin N → ℝ) (Rows (Fin N)) 2) ∧
        ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (α : ℝ),
          1 ≤ α → α ≤ b →
          (BaseLP M P R α → exp (c*N) ≤ Fintype.card R) ∧
          (BaseSDP M P R α → exp (c*N) ≤ Fintype.card R) := by
  obtain ⟨c,hc,N₀,h₀⟩ := exponential hb
  refine ⟨c,hc,N₀,?_⟩
  intro N hN
  obtain ⟨M,hM,hcaps,hlo⟩ := h₀ N hN
  obtain ⟨hr,⟨F⟩⟩ := upper_two hcaps
  rw [Fintype.card_fin] at hr
  exact ⟨M,hM,hcaps,hr,⟨F⟩,⟨F.toSDP⟩,hlo⟩

end FixedHost.Rank.SplitMatroid
