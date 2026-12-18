module

public import Lemmata.BoundedIndependence.FixedHost.Local.Sensitivity
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Local
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
It suffices for a low-degree extension of the table to be negative
on average at noisy column inputs. Its values there need not equal
a distance function. The extension can be different in every column.
-/
variable {I X Y R E : Type} [DecidableEq I] [Fintype I] [Fintype X] [Fintype Y]
  [Nonempty X] [Nonempty Y] [Fintype R] [AddCommGroup E] [Module ℝ E]
  {φ : X → Cube I} {ψ : Y → Cube I} {d t : ℕ} {u δ : ℝ} {M : X → Y → ℝ}

structure Witness (φ : X → Cube I) (ψ : Y → Cube I) (M : X → Y → ℝ)
    (d : ℕ) (u δ : ℝ) : Prop where
  bounded : ∀ x y, M x y ≤ 1
  extend : ∃ F : Y → Field I, (∀ y, Degree d (F y)) ∧ (∀ x y, M x y = F y (φ x)) ∧
    (𝔼 y, noise (rho u ^ 2) (F y) (ψ y)) ≤ -δ

namespace Witness

omit [Nonempty Y] in
lemma detects (h : Witness φ ψ M d u δ) (hφ : UniformTo φ t) (hd : 2*d ≤ t) :
    signed φ ψ d (rho u) M ≤ -δ := by
  obtain ⟨F,hF,he,hn⟩ := h.extend
  have he' : M = fun x y => F y (φ x) := funext fun x => funext (he x)
  rwa [he',signed_read hφ hd F hF]

lemma cancel {a b c : ℝ} (h : δ ≤ a * Real.exp (-b) * c) :
    δ * exp b ≤ a * c := by
  refine (mul_le_mul_of_nonneg_right h (Real.exp_pos b).le).trans (le_of_eq ?_)
  rw [mul_right_comm _ c, mul_assoc a, ← Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

theorem nonnegative (h : Witness φ ψ M d u δ) (hφ : UniformTo φ t) (hψ : UniformTo ψ t)
    (hd : 2*d ≤ t) (hu : 0 < u) (F : NNFactors M R) :
    δ * exp (speed u*d) ≤ 18 * Fintype.card R := by
  have hl := F.test h.bounded hφ hψ hd (rho_pos u).le (rho_le hu.le)
    (by positivity) (positive_approx hu d)
  apply cancel
  linarith [h.detects hφ hd]

theorem semidefinite (h : Witness φ ψ M d u δ) (hφ : UniformTo φ t) (hψ : UniformTo ψ t)
    (hd : 2*d ≤ t) (hu : 0 < u) (F : PSD.Factors M R) :
    δ * exp (speed u*d) ≤ 54 * (Fintype.card R:ℝ)^2 := by
  have hl := PSD.factor_test hφ hψ hd hu F h.bounded
  apply cancel
  linarith [h.detects hφ hd]

theorem lp (h : Witness φ ψ M d u δ) (hφ : UniformTo φ t) (hψ : UniformTo ψ t)
    (hd : 2*d ≤ t) (hu : 0 < u) (P : AffineLP M E R) :
    δ * exp (speed u*d) ≤ 18 * (Fintype.card R + 1 : ℝ) := by
  simpa only [Fintype.card_option,Nat.cast_add,Nat.cast_one] using
    h.nonnegative hφ hψ hd hu P.factor

theorem sdp (h : Witness φ ψ M d u δ) (hφ : UniformTo φ t) (hψ : UniformTo ψ t)
    (hd : 2*d ≤ t) (hu : 0 < u) (P : PSD.AffineSDP M E R) :
    δ * exp (speed u*d) ≤ 54 * (Fintype.card R + 1 : ℝ)^2 := by
  simpa only [Fintype.card_option,Nat.cast_add,Nat.cast_one] using
    h.semidefinite hφ hψ hd hu P.factor

end Witness

end FixedHost.Rank.Local
