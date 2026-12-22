module

public import Lemmata.TspBounds.Common.SmallSets

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Simultaneous selection. The exceptional-set budget is a constant
depending on the fixed test size K and the number of layers. -/
noncomputable section
namespace TspCount
open Finset FixedHost.Rank
open scoped BigOperators

def allowance (L K : ℕ) := 8*(reserve L K+1)

variable {I V Ω : Type} [Fintype I] [DecidableEq V] [Fintype V] [Fintype Ω] [Nonempty Ω]
  {L n d K : ℕ}

theorem supply {w : Ω → Port I → V} (h : Exposes n w) (hn : 0 < n)
    (hi : Fintype.card I = L*n) (hv : Fintype.card V = 3*n)
    (hd : multiplier L*d ≤ n) (hd' : d ≤ n) (hs : ∀ x, Separate (w x))
    (p : Ω → ℝ) (hp : ∀ x, 0 ≤ p x) (hb : (𝔼 x, p x) < 1/4) (K : ℕ) :
    ∃ x, p x < 1 ∧ IndependentTo (labels (w x)) (2*d) ∧ small (w x) K ≤ allowance L K := by
  let a := (allowance L K:ℝ)
  have ha : 0 < a := by unfold a allowance; positivity
  have hq : (𝔼 x, small (w x) K * a⁻¹) ≤ 1/8 := by
    rw [← expect_mul,← div_eq_mul_inv,div_le_iff₀ ha]
    refine (small_bound h hn hi hv K).trans ?_
    unfold a allowance
    push_cast
    linarith
  have hm : (𝔼 x, (p x + risk (w x) d + small (w x) K * a⁻¹)) < 1 := by
    rw [expect_add_distrib,expect_add_distrib]
    linarith [risk_estimate h hn hi hv hd]
  obtain ⟨x,hx⟩ := have_small hm
  have h₁ := hp x
  have h₂ := risk_nn (w x) d
  have h₃ := mul_nonneg (small_nn (w x) K) (inv_nonneg.mpr ha.le)
  refine ⟨x,by linarith,independentTo (hs x) (by omega) (by linarith),?_⟩
  have hh : small (w x) K / a ≤ 1 := by rw [div_eq_mul_inv]; linarith
  exact (div_le_one ha).mp hh

end TspCount
