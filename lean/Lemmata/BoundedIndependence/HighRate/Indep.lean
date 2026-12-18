module

public import Lemmata.BoundedIndependence.HighRate.Positive
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Formulations of maximum-weight independent sets. A formulation that is exact on all
independent sets and guarantees factor `α` restricts to a formulation of maximum-weight bases,
because every independent set lies in a basis and the weights are nonnegative. Hence the bounds
of Theorems D.1 and D.2 for bases apply verbatim to independent sets. -/
noncomputable section
open Finset
open FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid
open scoped Classical
open Real (exp log)
set_option linter.unusedSectionVars false
namespace HighRate

section Models
variable {E P : Type} [DecidableEq E] [Fintype E] [AddCommGroup P] [Module ℝ P]

/-- Formulations of maximum-weight independent sets with zero-one weights at factor `α`. -/
structure IndepModel (M : Matroid E) (ok : P → Prop) (α : ℝ) where
  point : Finset E → P
  price : Finset E → Form P
  feasible : ∀ I : Finset E, M.Indep I → ok (point I)
  exact_on : ∀ W I : Finset E, M.Indep I → (price W).atPt (point I) = ((W ∩ I).card : ℝ)
  guarantee : ∀ W p, ok p → ∃ I : Finset E, M.Indep I ∧ (price W).atPt p ≤ α * (W ∩ I).card

structure IndepLP (M : Matroid E) (P R : Type) [AddCommGroup P] [Module ℝ P] (α : ℝ) where
  H : R → Form P
  data : IndepModel M (Feasible H) α

structure IndepSDP (M : Matroid E) (P R : Type) [AddCommGroup P] [Module ℝ P] (α : ℝ) where
  pencil : PSD.Pencil P R
  data : IndepModel M pencil.ok α

variable {M : Matroid E} {ok : P → Prop} {α : ℝ}

/-- Restrict an independent-set formulation to bases. -/
def IndepModel.toModel (hα : 0 ≤ α) (D : IndepModel M ok α) : Model M ok α where
  point := D.point
  price := D.price
  feasible B hB := D.feasible B hB.indep
  exact_on W B hB := D.exact_on W B hB.indep
  guarantee W p hp := by
    obtain ⟨I, hI, hv⟩ := D.guarantee W p hp
    obtain ⟨C, hC, hsub⟩ := hI.exists_isBase_superset
    refine ⟨C.toFinset, by simpa using hC, ?_⟩
    have he : I ⊆ C.toFinset := by
      intro x hx; simpa using hsub (by simpa using hx)
    have hle : (W ∩ I).card ≤ (W ∩ C.toFinset).card :=
      card_le_card (inter_subset_inter (Subset.refl W) he)
    exact hv.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hα)

def IndepLP.toBase {R : Type} (hα : 0 ≤ α) (F : IndepLP M P R α) : BaseLP M P R α :=
  ⟨F.H, F.data.toModel hα⟩

def IndepSDP.toBase {R : Type} (hα : 0 ≤ α) (F : IndepSDP M P R α) : BaseSDP M P R α :=
  ⟨F.pencil, F.data.toModel hα⟩

/-- The maximization bounds of `Tower.Bounds` for independent-set formulations. -/
theorem bounds_indep {N : ℕ} {M : Matroid (Fin N)} {b c : ℝ} (H : Tower.Bounds b c M)
    (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (α : ℝ) (hα : 1 ≤ α) (hαb : α ≤ b) :
    (IndepLP M P R α → exp (c * N) ≤ Fintype.card R) ∧
    (IndepSDP M P R α → exp (c * N) ≤ Fintype.card R) := by
  obtain ⟨hL, hS⟩ := H.2.2.2.2.2 P R α hα hαb
  exact ⟨fun F => hL (F.toBase (by linarith)), fun F => hS (F.toBase (by linarith))⟩

end Models

namespace Family

/-- **Theorem D.1(1) for independent sets.** -/
theorem explicit_indep {b : ℝ} (hb1 : 1 ≤ b) (hb : b < 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (C : ∀ n, Choice (ratio n) n), ∀ N ≥ N₀,
      ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (α : ℝ), 1 ≤ α → α ≤ b →
        (IndepLP (explicitMatroid C N) P R α → exp (c / nearLog N * N) ≤ Fintype.card R) ∧
        (IndepSDP (explicitMatroid C N) P R α → exp (c / nearLog N * N) ≤ Fintype.card R) := by
  obtain ⟨c, hc, N₀, H⟩ := explicit_max hb1 hb
  exact ⟨c, hc, N₀, fun C N hN P R _ _ _ α hα hαb => bounds_indep (H C N hN) P R α hα hαb⟩

/-- **Theorem D.2 (explicit part) for independent sets.** -/
theorem cutoff_indep {b : ℝ} (hb1 : 1 ≤ b) (hb : b < 2) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (C : ∀ n, Choice (cutoffRatio b) n), ∀ N ≥ N₀,
      ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (α : ℝ), 1 ≤ α → α ≤ b →
        (IndepLP (cutoffMatroid b C N) P R α →
          exp (c / (log N)^(5/2:ℝ) * N) ≤ Fintype.card R) ∧
        (IndepSDP (cutoffMatroid b C N) P R α →
          exp (c / (log N)^(5/2:ℝ) * N) ≤ Fintype.card R) := by
  obtain ⟨c, hc, N₀, H⟩ := cutoff_max hb1 hb
  exact ⟨c, hc, N₀, fun C N hN P R _ _ _ α hα hαb => bounds_indep (H C N hN) P R α hα hαb⟩

/-- Choices exist at every level (inner codes by counting), so the statements for all choices
are not vacuous. -/
theorem choices_exist : Nonempty (∀ n, Choice (ratio n) n) ∧
    ∀ b : ℝ, Nonempty (∀ n, Choice (cutoffRatio b) n) :=
  ⟨⟨defaultChoice⟩, fun b => ⟨fun n => Choice.default (cutoff_two b n) n⟩⟩

end Family
end HighRate
