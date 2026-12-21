module

public import Lemmata.RL.PolicyGradient
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Inv

@[expose] public section

/-!
# The softmax parametrization

The softmax policy of logits `θ` is `π_θ(s, a) = exp θ(s, a) / Σ_b exp θ(s, b)`. Its derivative
is `π_θ(s, a) (e_{s,a} - Σ_b π_θ(s, b) e_{s,b})`, and by the policy gradient theorem the
gradient of the expected cost in the logits has the coordinates
`D^{π_θ}_μ(s) π_θ(s, a) A^{π_θ}(s, a)`.
-/

namespace Lemmata.RL

open Function Filter
open scoped Topology BigOperators

noncomputable section

variable {S A : Type*} [Fintype S] [Fintype A]

/-- The **softmax policy** of the logits `θ`. -/
def softmax (θ : S → A → ℝ) : S → A → ℝ :=
  fun s a => Real.exp (θ s a) / ∑ b, Real.exp (θ s b)

omit [Fintype S] in
theorem softmax_pos [Nonempty A] (θ : S → A → ℝ) (s : S) (a : A) : 0 < softmax θ s a := by
  have : 0 < ∑ b, Real.exp (θ s b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  unfold softmax
  positivity

omit [Fintype S] in
theorem softmax_isPolicy [Nonempty A] (θ : S → A → ℝ) : IsPolicy (softmax θ) := by
  intro s
  refine ⟨fun a => (softmax_pos θ s a).le, ?_⟩
  have : 0 < ∑ b, Real.exp (θ s b) :=
    Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  simp only [softmax, ← Finset.sum_div]
  exact div_self this.ne'

/-- The coordinate `θ ↦ θ(s, a)` as a continuous linear map. -/
def coord (s : S) (a : A) : (S → A → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : A => ℝ) a).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S => A → ℝ) s)

omit [Fintype S] [Fintype A] in
theorem coord_apply (s : S) (a : A) (θ : S → A → ℝ) : coord s a θ = θ s a := rfl

/-- **The derivative of the softmax policy**: `π_θ(s, a) (e_{s,a} - Σ_b π_θ(s, b) e_{s,b})`. -/
theorem hasFDerivAt_softmax [Nonempty A] (θ₀ : S → A → ℝ) (s : S) (a : A) :
    HasFDerivAt (fun θ => softmax θ s a)
      (softmax θ₀ s a • (coord s a - ∑ b, softmax θ₀ s b • coord s b)) θ₀ := by
  set Z := ∑ b, Real.exp (θ₀ s b) with hZ
  have hZ0 : 0 < Z := Finset.sum_pos (fun b _ => Real.exp_pos _) Finset.univ_nonempty
  have hc : ∀ s a, HasFDerivAt (fun θ : S → A → ℝ => θ s a) (coord s a) θ₀ :=
    fun s a => (coord s a).hasFDerivAt
  have hnum : HasFDerivAt (fun θ : S → A → ℝ => Real.exp (θ s a))
      (Real.exp (θ₀ s a) • coord s a) θ₀ := HasFDerivAt.exp (hc s a)
  have hden : HasFDerivAt (fun θ : S → A → ℝ => ∑ b, Real.exp (θ s b))
      (∑ b, Real.exp (θ₀ s b) • coord s b) θ₀ :=
    HasFDerivAt.fun_sum fun b _ => HasFDerivAt.exp (hc s b)
  have hinv : HasFDerivAt (fun θ : S → A → ℝ => (∑ b, Real.exp (θ s b))⁻¹)
      ((-(Z ^ 2)⁻¹) • ∑ b, Real.exp (θ₀ s b) • coord s b) θ₀ :=
    (hasDerivAt_inv hZ0.ne').comp_hasFDerivAt θ₀ hden
  have hmul := hnum.mul hinv
  have e : (fun θ : S → A → ℝ => softmax θ s a) =
      fun θ => Real.exp (θ s a) * (∑ b, Real.exp (θ s b))⁻¹ := by
    funext θ; simp [softmax, div_eq_mul_inv]
  rw [e]
  convert hmul using 1
  ext h
  simp only [softmax, smul_apply, sub_apply, add_apply, smul_eq_mul, coord_apply]
  rw [sum_apply, sum_apply]
  simp only [smul_apply, smul_eq_mul, coord_apply, Finset.mul_sum]
  rw [← hZ]
  field_simp
  have h1 : ∑ x, Real.exp (θ₀ s x) * h s x / Z = (∑ x, Real.exp (θ₀ s x) * h s x) / Z := by
    rw [Finset.sum_div]
  have h2 : ∑ x, -(Real.exp (θ₀ s a) * Real.exp (θ₀ s x) * h s x / Z ^ 2) =
      -(Real.exp (θ₀ s a) / Z ^ 2 * ∑ x, Real.exp (θ₀ s x) * h s x) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [h1, h2]
  field_simp
  ring

namespace MDP

variable (M : MDP S A)

/-- **The softmax policy gradient.** In the logits, the expected cost has the gradient with the
coordinates `D^{π_θ}_μ(s) π_θ(s, a) A^{π_θ}(s, a)`. -/
theorem softmax_policy_gradient [Nonempty A] (θ₀ : S → A → ℝ) {μ : StateValues S}
    (hμ : IsProbabilityRow μ) :
    HasFDerivAt (fun θ => M.polCost (softmax θ) μ)
      (∑ s, ∑ a, (M.occupancy (softmax θ₀) μ s * softmax θ₀ s a *
        M.advantage (softmax θ₀) (s, a)) • coord s a) θ₀ := by
  have h := M.hasFDerivAt_polCost softmax softmax_isPolicy
    (fun s a => hasFDerivAt_softmax θ₀ s a) hμ
  convert h using 1
  ext k
  simp only [sum_apply, smul_apply, sub_apply, smul_eq_mul, coord_apply, polGrad]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hV := M.polValue_eq_sum (softmax_isPolicy θ₀) s
  simp only [advantage]
  have e1 : ∑ a, M.occupancy (softmax θ₀) μ s * softmax θ₀ s a *
      (M.polQ (softmax θ₀) (s, a) - M.polValue (softmax θ₀) s) * k s a =
      M.occupancy (softmax θ₀) μ s * (∑ a, softmax θ₀ s a * M.polQ (softmax θ₀) (s, a) * k s a) -
        M.occupancy (softmax θ₀) μ s * M.polValue (softmax θ₀) s *
          ∑ a, softmax θ₀ s a * k s a := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  have e2 : ∑ a, M.occupancy (softmax θ₀) μ s * M.polQ (softmax θ₀) (s, a) *
      (softmax θ₀ s a * (k s a - ∑ b, softmax θ₀ s b * k s b)) =
      M.occupancy (softmax θ₀) μ s * (∑ a, softmax θ₀ s a * M.polQ (softmax θ₀) (s, a) * k s a) -
        M.occupancy (softmax θ₀) μ s * (∑ a, softmax θ₀ s a * M.polQ (softmax θ₀) (s, a)) *
          ∑ b, softmax θ₀ s b * k s b := by
    set D := M.occupancy (softmax θ₀) μ s
    set W := ∑ b, softmax θ₀ s b * k s b
    have hterm : ∀ a, D * M.polQ (softmax θ₀) (s, a) * (softmax θ₀ s a * (k s a - W)) =
        D * (softmax θ₀ s a * M.polQ (softmax θ₀) (s, a) * k s a) -
          (D * W) * (softmax θ₀ s a * M.polQ (softmax θ₀) (s, a)) := fun a => by ring
    rw [Finset.sum_congr rfl fun a _ => hterm a, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum]
    ring
  rw [e1, e2, ← hV]

end MDP

end

end Lemmata.RL
