module

public import Lemmata.RLModelMismatch.Proof.Visit
public import Lemmata.RLModelMismatch.Proof.SampledSarsa
public import Lemmata.RLModelMismatch.Proof.Independent

@[expose] public section

namespace Lemmata.RLModelMismatch
open MeasureTheory Filter Function
open scoped Topology Classical
noncomputable section

export Lemmata.RL (visits_tendsto)
namespace RowSampling
export Lemmata.RL.RowSampling (select)
end RowSampling

namespace Uncertainty
variable {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : Simulator S A}
  (C : Uncertainty M) [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ} [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  {V : ℕ → Ω → S × A} {a : S × A → ℕ → ℝ} {X : ℕ → Ω → S}

omit mΩ [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A] in
/-- The selected state-action pair takes one sample update at its own local
step size. Every unselected entry is unchanged. -/
theorem visit_q_step (V : ℕ → Ω → S × A) (X : ℕ → Ω → S) (a : S × A → ℕ → ℝ) (q₀ : QTable S A) : (
    let q := (M.qOracle C.proxyOffsets).visitRun a q₀ V X
    (∀ ω, q 0 ω = q₀) ∧ ∀ n ω i, q (n+1) ω i =
      if V n ω = i then M.sampleUpdate C.proxyOffsets (a i (visits V n ω i)) (q n ω) i (X n ω)
      else q n ω i) := by
  intro q
  refine ⟨fun _ => rfl, fun n ω i => ?_⟩
  by_cases h : V n ω = i
  · simp only [q, FiniteOracle.visitRun, visitStep, h, ite_true]; rfl
  · simp [q, FiniteOracle.visitRun, visitStep, h]

/-- Asynchronous Theorem 3.3, allowing adaptive row selection and local clocks. -/
theorem visit_q_limit (hX : VisitSampling μ ℱ M.nominal V X) (ha : ∀ i, RobbinsMonro (a i))
    (hvis : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => visits V n ω i) atTop atTop)
    (q₀ : QTable S A) {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (hk : M.discount * (1 + β) < 1) : (
    let q := (M.qOracle C.proxyOffsets).visitRun a q₀ V X
    let v := C.proxyQ hβ hnear hk
    let e := M.discount * β * ‖C.robustQ‖ / (1 - M.discount * (1 + β))
    ‖v - C.robustQ‖ ≤ e ∧ ∀ᵐ ω ∂μ, Tendsto (fun n => q n ω) atTop (𝓝 v) ∧
      ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n ω) → IsGreedy π v ∧
        ‖C.policyValue π - greedyValues C.robustQ‖ ≤ e ∧
        ‖C.policyQ π - C.robustQ‖ ≤ M.discount * e) := by
  apply C.q_limit_of_oracle ((M.qOracle C.proxyOffsets).visitRun a q₀ V X) hβ hnear hk
  exact fun v => (M.qOracle C.proxyOffsets).ae_visit_limit a q₀ hX ha hvis v
    (mul_nonneg M.discount_nonneg (by positivity)) hk

/-- Asynchronous corrected SARSA with the conditional triple law of the visited
pair. The next visited pair may depend on the draw. -/
theorem visit_sarsa_limit {Y : ℕ → Ω → S × Bool × A} {δ : ℝ} (hd : 0 ≤ δ) (hd₁ : δ ≤ 1)
    (hX : VisitSampling μ ℱ (M.sarsaLaw δ) V Y) (ha : ∀ i, RobbinsMonro (a i))
    (hvis : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => visits V n ω i) atTop atTop)
    (q₀ : QTable S A) {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (hk : M.discount * (1 + β + 2 * δ) < 1) : (
    let q := (M.sarsaOracle C.proxyOffsets hd hd₁).visitRun a q₀ V Y
    let e := M.discount * (β + 2 * δ) * ‖C.robustQ‖ / (1 - M.discount * (1 + β + 2 * δ))
    ∃ v, IsFixedPt (M.sarsaMean C.proxyOffsets δ) v ∧ ‖v - C.robustQ‖ ≤ e ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => q n ω) atTop (𝓝 v) ∧
        ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n ω) → IsGreedy π v ∧
          ‖C.policyQ π - C.robustQ‖ ≤ M.discount * e) := by
  apply C.sarsa_limit_of_oracle ((M.sarsaOracle C.proxyOffsets hd hd₁).visitRun a q₀ V Y) hd hβ hnear hk
  exact fun v => (M.sarsaOracle C.proxyOffsets hd hd₁).ae_visit_limit a q₀ hX ha hvis v
    (mul_nonneg M.discount_nonneg (by positivity)) hk

end Uncertainty
end
end Lemmata.RLModelMismatch
