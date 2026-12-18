module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Extensions
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
With the evaluation codes supplied, the exact decoder and the two
approximation results again hold simultaneously. Neither the codes
nor the padded matroid depend on the minimum-cost factor.
-/
open Power
namespace Tower
variable {F : Type} [_root_.Field F] [Fintype F] {h D B : ℕ} {b : ℝ}

theorem combined (σ : Cube (Fin h) ≃ F) (hD : 1 < D) (hB : 15 ≤ B)
    (hb : b*(1/2+3/B) < 1)
    (stage : ∀ t : ℕ, 0 < t → Level F B (D^t)) :
    ∃ c g : ℝ, 0 < c ∧ 0 < g ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ (t : ℕ) (ht : 0 < t) (e : Grid (B*D^t) h ↪ Fin N),
        Decodes (stage t ht) e σ ∧ Bounds b c ((stage t ht).matroid e σ) ∧
        Tradeoff g N ((stage t ht).matroid e σ) := by
  classical
  have hp : 0 < B := by omega
  have hk := unitRate_pos hD hp h
  obtain ⟨c,hc,N₀,h₀⟩ := conditional σ hD hp hb stage
  refine ⟨c,coefficient h (unitRate D B h),hc,coefficient_pos h hk,N₀,?_⟩
  intro N hN
  obtain ⟨t,ht,e,hrate,hd,hdec,hm⟩ := h₀ N hN
  exact ⟨t,ht,e,hdec,hm,tradeoff (stage t ht) e σ hB hk hrate hd⟩

end Tower

end FixedHost.Rank.SplitMatroid
