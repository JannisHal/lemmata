module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Linked
public import Lemmata.BoundedIndependence.FixedHost.PSD.Linked
public import Mathlib

/-!
# Corollary 6.2 of the main paper for every fixed fraction

On a good host every fixed fraction `0 < η ≤ 1` of violated equations of the far right-hand
sides needs linear and semidefinite formulations of size `exp(f m)`, with `f` depending only on
`η` and the independence ratio `κ`. This is part (i) of Corollary 6.2 for every fixed
`0 < η ≤ Δ`, not only for `η = Δ`.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset Filter FixedHost FixedHost.Rank
open Real (exp log)

namespace Paper

variable {L n : ℕ} {κ δ : ℝ} {S : Fin (L*n) → Finset (Fin (3*n))} {D : Finset (Fin (L*n))}

/-- Linear formulations: every fixed fraction `η` costs `exp(scale κ η^{3/2}/4 · m)`. -/
lemma hard_fraction (g : GoodHost L n κ δ S D) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) :
    Rank.Hard S (word D) η (exp (scale κ * η^(3/2:ℝ) / 4 * ↑(L*n))) := by
  intro E R _ _ _ P
  have hm : 1 ≤ ((L*n:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ L*n by have := g.large; omega)
  refine le_trans ?_ (g.prices _ η hη.le hη' E R P)
  apply Real.exp_le_exp.mpr
  linarith [Real.log_nonneg hm]

/-- Semidefinite formulations: every fixed fraction `η` costs `exp(scale κ η^{3/2}/16 · m)`. -/
lemma hard_fraction_psd (g : GoodHost L n κ δ S D) (hκ : 0 < κ) {η : ℝ} (hη : 0 < η)
    (hη' : η ≤ 1) :
    PSD.Hard S (word D) η (exp (scale κ * η^(3/2:ℝ) / 16 * ↑(L*n))) := by
  intro E R _ _ _ P
  have hm : 1 ≤ ((L*n:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ L*n by have := g.large; omega)
  refine le_trans ?_ (PSD.host_prices g hκ _ η hη.le hη' E R P)
  apply Real.exp_le_exp.mpr
  have hl := Real.log_nonneg hm
  have : scale κ * η^(3/2:ℝ) / 16 * ↑(L*n) = scale κ * ↑(L*n) * η^(3/2:ℝ) / 16 := by ring
  rw [this]
  linarith

end Paper

end Lemmata.BoundedIndependence
