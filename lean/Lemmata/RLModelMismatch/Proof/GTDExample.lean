module

public import Lemmata.RLModelMismatch.Proof.GTDLimit

@[expose] public section

namespace Lemmata.RLModelMismatch.LinearGTD.Expanding
open Lemmata.RL MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

/-- Both rows of the evaluated policy lead to the second state. -/
def φ (i : Bool) : ℝ := if i then 2 else 1

def p (i : Bool) : ℝ := if i then 1/10 else 9/10

lemma hp : IsProbabilityRow p := by
  refine ⟨fun i => ?_,by norm_num [p]⟩
  unfold p; split <;> norm_num

def s (i : Bool) : Observation ℝ := ⟨1,φ i,φ i - (9/10) * φ true⟩

def A : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ (-17/25) (by norm_num)).toContinuousLinearEquiv

def W : ℝ ≃L[ℝ] ℝ := (LinearEquiv.smulOfNeZero ℝ ℝ (13/10) (by norm_num)).toContinuousLinearEquiv

/-- An expanding projected Bellman equation. The second line characterizes weighted
least squares by orthogonality of its residual to the feature column. -/
theorem equations : system p s A ∧ gram p s W ∧ A.symm (rhs p s) = -55/34 ∧
    (∀ θ t : ℝ, (∑ i, p i * φ i * (1 + (9/10) * φ true * θ - φ i * t)) = 0 ↔
      t = 11/13 + (99/65) * θ) ∧ (1 : ℝ) < 99/65 := by
  refine ⟨fun x => ?_,fun x => ?_,?_,fun θ t => ?_,by norm_num⟩
  · change (-17/25)*x = ∑ j, p j * (x * (s j).r * (s j).φ)
    norm_num [p,s,φ]; ring
  · change (13/10)*x = ∑ j, p j * (x * (s j).φ * (s j).φ)
    norm_num [p,s,φ]; ring
  · apply A.injective
    rw [A.apply_symm_apply]
    change rhs p s = (-17/25)*(-55/34)
    norm_num [rhs,p,s,φ]
  · norm_num [p,φ]; constructor <;> intro h <;> linarith

def ordinary (X : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | n+1 =>
    let θ := ordinary X n
    θ + 1/(n+1:ℝ) * (s (X n)).td θ * φ (X n)

/-- The separation from ordinary TD is pathwise, not just a comparison of mean fields. -/
theorem ordinary_failure (X : ℕ → Bool) :
    (∀ n, 0 ≤ ordinary X n) ∧ ¬ Tendsto (ordinary X) atTop (𝓝 (-55/34)) := by
  have h (n : ℕ) : 0 ≤ ordinary X n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have ha : 0 ≤ 1 / (n+1:ℝ) := by positivity
      have hb : 1 / (n+1:ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
      rw [ordinary]
      change 0 ≤ ordinary X n + 1/(n+1:ℝ) * (1 - ordinary X n * (φ (X n) - 9/10 * φ true)) * φ (X n)
      rw [one_div] at ha hb
      cases X n <;> norm_num [φ] <;> nlinarith only [ih,ha,mul_nonneg ha ih,
        mul_nonneg (sub_nonneg.mpr hb) ih]
  exact ⟨h,fun ht => (by norm_num : (-55/34:ℝ) < 0).not_ge (ge_of_tendsto' ht h)⟩

/-- Both corrected methods reach the repelling root of the ordinary TD mean, on
independent data, for any starting parameters and separated power schedules. -/
theorem independent_limit {r : ℝ} (hr : 1/2 < r) (hr₁ : r < 1) (tdc : Bool) (θ₀ w₀ : ℝ) : (
    let X := fun n (ω : ℕ × Unit → Bool) => ω (n,())
    let q := run s tdc (fun n => 1/(n+1:ℝ)) (fun n => 1/(n+1:ℝ)^r) θ₀ w₀ X
    ∀ᵐ ω ∂productLaw (fun _ : Unit => p) (fun _ => hp),
      Tendsto (fun n => (q n ω).1) atTop (𝓝 (-55/34)) ∧ Tendsto (fun n => (q n ω).2) atTop (𝓝 0)) := by
  intro X q
  have h := (joint_limit (X := X) hp (product_sampling (fun _ : Unit => p) (fun _ => hp)).2
    (power_steps hr hr₁) s A W equations.1 equations.2.1 tdc θ₀ w₀).2
  rw [← equations.2.2.1]
  exact h.mono fun _ hw => ⟨hw.1,hw.2.2⟩

end
end Lemmata.RLModelMismatch.LinearGTD.Expanding
