module

public import Lemmata.RLModelMismatch.Proof.Recurrence

@[expose] public section

namespace Lemmata.RLModelMismatch
open MeasureTheory Filter Function
open scoped Topology Classical
noncomputable section

namespace FiniteOracle
export Lemmata.RL.FiniteOracle (feedback row draw feedback_eq row_next feedback_sampling)
end FiniteOracle

namespace Simulator
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (M : Simulator S A)
  (U : S × A → RowSet S) {δ : ℝ} (hd : 0 ≤ δ) (hd₁ : δ ≤ 1) (a : S × A → ℕ → ℝ)
  (q₀ : QTable S A) (i₀ : S × A)

/-- The nonexploring branch chooses a minimizer in the pre-update table. -/
def behavior (q : QTable S A) (_ : S × A) (y : S × Bool × A) : S × A :=
  (y.1, if y.2.1 then y.2.2 else (exists_greedy_action q y.1).choose)

def onlineRow := (M.sarsaOracle U hd hd₁).row a q₀ i₀ behavior

def onlineDraw := (M.sarsaOracle U hd hd₁).draw a q₀ i₀ behavior

def onlineSarsa := (M.sarsaOracle U hd hd₁).visitRun a q₀ (M.onlineRow U hd hd₁ a q₀ i₀)
  (M.onlineDraw U hd hd₁ a q₀ i₀)

/-- Q-learning on the same trajectory, using just the state of each observation. -/
def onlineQ := (M.qOracle U).visitRun a q₀ (M.onlineRow U hd hd₁ a q₀ i₀)
  (fun n ω => (M.onlineDraw U hd hd₁ a q₀ i₀ n ω).1)

/-- The state and action supplying the sampled continuation are precisely those
visited next, even on a self-loop. The support still uses the greedy minimum. -/
theorem online_step : (
    let V := M.onlineRow U hd hd₁ a q₀ i₀
    let Y := M.onlineDraw U hd hd₁ a q₀ i₀
    let q := M.onlineSarsa U hd hd₁ a q₀ i₀
    (∀ ω, V 0 ω = i₀ ∧ q 0 ω = q₀) ∧ ∀ n ω,
      V (n+1) ω = behavior (q n ω) (V n ω) (Y n ω) ∧
      (∀ i, q (n+1) ω i = if V n ω = i then
        (1 - a i (visits V n ω i)) * q n ω i + a i (visits V n ω i) *
          M.sarsaTarget U (q n ω) i (V (n+1) ω).1 (V (n+1) ω).2 else q n ω i)) := by
  intro V Y q
  refine ⟨fun _ => ⟨rfl,rfl⟩, fun n ω => ?_⟩
  have hr : V (n+1) ω = behavior (q n ω) (V n ω) (Y n ω) :=
    (M.sarsaOracle U hd hd₁).row_next a q₀ i₀ behavior n ω
  refine ⟨hr, fun i => ?_⟩
  have ht : M.sarsaObservation U (q n ω) i (Y n ω) =
      M.sarsaTarget U (q n ω) i (V (n+1) ω).1 (V (n+1) ω).2 := by
    rw [hr]
    cases h : (Y n ω).2.1
    · simp [behavior, sarsaObservation, h, sampleTarget, sarsaTarget, (exists_greedy_action _ _).choose_spec]
    · simp [behavior, sarsaObservation, h]
  change (1 - visitStep V a n ω i) * q n ω i + visitStep V a n ω i *
    M.sarsaObservation U (q n ω) i (Y n ω) = _
  rw [ht]
  by_cases hv : V n ω = i <;> simp [visitStep,hv]

variable [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A]

/-- One exploratory trajectory supplies both training laws and visits every
pair infinitely often, from any initial pair and table. -/
theorem online_sampling (hc : M.Communicating) (hd₀ : 0 < δ) : (
    let μ := productLaw (M.sarsaLaw δ) (M.sarsaLaw_prob hd hd₁)
    let ℱ := pastDraws (S × A) (S × Bool × A)
    let V := M.onlineRow U hd hd₁ a q₀ i₀
    let Y := M.onlineDraw U hd hd₁ a q₀ i₀
    VisitSampling μ ℱ (M.sarsaLaw δ) V Y ∧
    VisitSampling μ ℱ M.nominal V (fun n ω => (Y n ω).1) ∧
    ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => visits V n ω i) atTop atTop) := by
  have h := (M.sarsaOracle U hd hd₁).feedback_sampling a q₀ i₀ behavior
  refine ⟨h, M.state_sampling h, M.exploration_visits hc hd₀ h ?_⟩
  intro n ω hy
  rw [(M.online_step U hd hd₁ a q₀ i₀).2 n ω |>.1]
  simp [behavior, onlineDraw, hy]

end Simulator

namespace Uncertainty
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] {M : Simulator S A}
  (C : Uncertainty M) [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  {δ β : ℝ} {a : S × A → ℕ → ℝ}

/-- Off-policy Q-learning along one exploratory SARSA trajectory. The exploration
rate affects visitation, not the limiting Q-table or the contraction test. -/
theorem online_q_limit (hd : 0 < δ) (hd₁ : δ ≤ 1) (hc : M.Communicating)
    (ha : ∀ i, RobbinsMonro (a i)) (q₀ : QTable S A) (i₀ : S × A)
    (hβ : 0 ≤ β) (hnear : C.MismatchBound β) (hk : M.discount * (1 + β) < 1) : (
    let μ := productLaw (M.sarsaLaw δ) (M.sarsaLaw_prob hd.le hd₁)
    let q := M.onlineQ C.proxyOffsets hd.le hd₁ a q₀ i₀
    let v := C.proxyQ hβ hnear hk
    let e := M.discount * β * ‖C.robustQ‖ / (1 - M.discount * (1 + β))
    ∀ᵐ ω ∂μ, Tendsto (fun n => q n ω) atTop (𝓝 v) ∧
      ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n ω) → IsGreedy π v ∧
        ‖C.policyValue π - greedyValues C.robustQ‖ ≤ e ∧ ‖C.policyQ π - C.robustQ‖ ≤ M.discount * e) := by
  obtain ⟨_,hX,hv⟩ := M.online_sampling C.proxyOffsets hd.le hd₁ a q₀ i₀ hc hd
  exact (C.visit_q_limit hX ha hv q₀ hβ hnear hk).2

/-- On-policy SARSA on the very same trajectory instead has the exploratory limit. -/
theorem online_sarsa_limit (hd : 0 < δ) (hd₁ : δ ≤ 1) (hc : M.Communicating)
    (ha : ∀ i, RobbinsMonro (a i)) (q₀ : QTable S A) (i₀ : S × A)
    (hβ : 0 ≤ β) (hnear : C.MismatchBound β) (hk : M.discount * (1 + β + 2 * δ) < 1) : (
    let μ := productLaw (M.sarsaLaw δ) (M.sarsaLaw_prob hd.le hd₁)
    let q := M.onlineSarsa C.proxyOffsets hd.le hd₁ a q₀ i₀
    let e := M.discount * (β + 2 * δ) * ‖C.robustQ‖ / (1 - M.discount * (1 + β + 2 * δ))
    ∃ v, IsFixedPt (M.sarsaMean C.proxyOffsets δ) v ∧ ‖v - C.robustQ‖ ≤ e ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => q n ω) atTop (𝓝 v) ∧
        ∀ᶠ n in atTop, ∀ π, IsGreedy π (q n ω) → IsGreedy π v ∧
          ‖C.policyQ π - C.robustQ‖ ≤ M.discount * e) := by
  obtain ⟨hX,_,hv⟩ := M.online_sampling C.proxyOffsets hd.le hd₁ a q₀ i₀ hc hd
  exact C.visit_sarsa_limit hd.le hd₁ hX ha hv q₀ hβ hnear hk

end Uncertainty
end
end Lemmata.RLModelMismatch
