module

public import Lemmata.RL.QLearning
public import Lemmata.RL.AffineDrift
public import Lemmata.RL.Recurrence
public import Lemmata.RL.CoupledLimit
public import Lemmata.RL.Adaptive
public import Lemmata.RL.Stationarity
public import Lemmata.RL.Approximation
public import Lemmata.RL.Residual
public import Lemmata.RL.Softmax
public import Lemmata.RL.ProjectedPG
public import Lemmata.RL.NPG
public import Lemmata.RL.InexactNPG
public import Lemmata.RL.SampledPG

@[expose] public section

namespace Lemmata.RL
open scoped Classical

-- DOCS_BEGIN_MAIN
/-- The selected-pair recursion is exactly the familiar Q-learning update,
with the step indexed by previous visits to this pair. -/
theorem MDP.q_learning_step {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : MDP S A) (a : S × A → ℕ → ℝ) (q₀ : QTable S A)
    (V : ℕ → Ω → S × A) (X : ℕ → Ω → S) : (
    let q := M.samples.visitRun a q₀ V X
    (∀ ω, q 0 ω = q₀) ∧ ∀ n ω i,
      q (n+1) ω i = if V n ω = i then
        let b := a i (visits V n ω i)
        (1-b) * q n ω i + b * (M.cost i + M.discount * greedyValues (q n ω) (X n ω))
      else q n ω i) := by
  intro q
  refine ⟨fun _ => rfl, fun n ω i => ?_⟩
  by_cases h : V n ω = i
  · simp only [q, FiniteOracle.visitRun, visitStep, h, ite_true]; rfl
  · simp [q, FiniteOracle.visitRun, visitStep, h]
-- DOCS_END_MAIN

end Lemmata.RL
