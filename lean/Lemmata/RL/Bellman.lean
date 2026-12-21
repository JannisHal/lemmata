module

public import Lemmata.RL.Greedy
public import Lemmata.RL.Process

@[expose] public section

namespace Lemmata.RL
open Function Filter
open scoped Topology
noncomputable section

/-- A monotone one-step cost evaluator. The continuation need not enter linearly.
The modulus is shared by the control and all policy-evaluation operators. -/
structure Backup (S A : Type*) [Fintype S] [Fintype A] where
  rows : StateValues S → QTable S A
  discount : ℝ
  nonneg : 0 ≤ discount
  lt_one : discount < 1
  mono : Monotone rows
  bound : ∀ v w, ‖rows v - rows w‖ ≤ discount * ‖v - w‖

variable {S A : Type*} [Fintype S] [Fintype A]

namespace Backup
variable (B : Backup S A)

def evaluate (π : S → A) (v : StateValues S) : StateValues S := fun s => B.rows v (s,π s)

lemma evaluation_mono (π : S → A) : Monotone (B.evaluate π) :=
  fun _ _ h s => B.mono h (s,π s)

theorem evaluation_contracts (π : S → A) :
    ContractingWith (⟨B.discount, B.nonneg⟩ : NNReal) (B.evaluate π) := by
  refine ⟨B.lt_one, LipschitzWith.of_dist_le_mul fun v w => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg B.nonneg (norm_nonneg _))).mpr
  exact fun s => (norm_le_pi_norm (B.rows v - B.rows w) (s,π s)).trans (B.bound v w)

def value (π : S → A) : StateValues S := (B.evaluation_contracts π).fixedPoint _

lemma value_fixed (π : S → A) : IsFixedPt (B.evaluate π) (B.value π) :=
  (B.evaluation_contracts π).fixedPoint_isFixedPt

variable [Nonempty A]

def control (q : QTable S A) : QTable S A := B.rows (greedyValues q)

theorem control_contracts : ContractingWith (⟨B.discount, B.nonneg⟩ : NNReal) B.control := by
  refine ⟨B.lt_one, LipschitzWith.of_dist_le_mul fun q u => ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact (B.bound (greedyValues q) (greedyValues u)).trans
    (mul_le_mul_of_nonneg_left (greedyValues_nonexpansive q u) B.nonneg)

def optimalQ : QTable S A := B.control_contracts.fixedPoint _

lemma optimalQ_fixed : IsFixedPt B.control B.optimalQ := B.control_contracts.fixedPoint_isFixedPt

/-- Deterministic iteration from any starting table. -/
theorem control_limit (q : QTable S A) :
    Tendsto (fun n => B.control^[n] q) atTop (𝓝 B.optimalQ) ∧
      ∀ u, IsFixedPt B.control u ↔ u = B.optimalQ := by
  refine ⟨B.control_contracts.tendsto_iterate_fixedPoint q, fun u => ⟨?_, ?_⟩⟩
  · exact fun hu => B.control_contracts.fixedPoint_unique hu
  · rintro rfl; exact B.optimalQ_fixed

lemma optimal_le {q : QTable S A} (hq : IsFixedPt B.control q) (π : S → A) :
    greedyValues q ≤ B.value π := by
  apply le_fixed_of_le_map (B.evaluation_contracts π) (B.evaluation_mono π) _ (B.value_fixed π)
  intro s
  exact (greedyValues_le q s (π s)).trans (congrFun hq.eq (s,π s)).ge

/-- Supersolutions certify both the deployed value and the cost of any prescribed first action. -/
theorem sandwich {q u : QTable S A} (hq : IsFixedPt B.control q) (hu : B.control u ≤ u)
    {π : S → A} (hπ : IsGreedy π u) :
    (greedyValues q ≤ B.value π ∧ B.value π ≤ greedyValues u) ∧
    (q ≤ B.rows (B.value π) ∧ B.rows (B.value π) ≤ u) := by
  have hv : B.value π ≤ greedyValues u :=
    fixed_le_of_map_le (B.evaluation_contracts π) (B.evaluation_mono π)
      (fun s => (hu (s,π s)).trans (hπ s).le) (B.value_fixed π)
  have hlo := B.optimal_le hq π
  exact ⟨⟨hlo,hv⟩, hq.eq.ge.trans (B.mono hlo), (B.mono hv).trans hu⟩

/-- A stationary minimizing policy exists; every minimizing selector is optimal. -/
theorem greedy_optimal : (∃ π, IsGreedy π B.optimalQ) ∧
    (∀ π, greedyValues B.optimalQ ≤ B.value π) ∧
    ∀ π, IsGreedy π B.optimalQ → B.value π = greedyValues B.optimalQ := by
  refine ⟨exists_greedy _, B.optimal_le B.optimalQ_fixed, fun π hπ => ?_⟩
  obtain ⟨hl,hu⟩ := (B.sandwich B.optimalQ_fixed B.optimalQ_fixed.eq.le hπ).1
  exact le_antisymm hu hl

end Backup

namespace MDP
variable (M : MDP S A)

/-- The expected discounted one-step cost under the specified transition rows. -/
def backup : Backup S A where
  rows v i := M.cost i + M.discount * rowDot (M.nominal i) v
  discount := M.discount
  nonneg := M.discount_nonneg
  lt_one := M.discount_lt_one
  mono := fun _ _ h i => add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (rowDot_mono_right (M.nominal_prob i).1 h) M.discount_nonneg)
  bound := by
    intro v w
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg M.discount_nonneg (norm_nonneg _))).mpr
    intro i
    simp only [Pi.sub_apply, Real.norm_eq_abs, add_sub_add_left_eq_sub, ← mul_sub,
      ← rowDot_sub_right, abs_mul, abs_of_nonneg M.discount_nonneg]
    apply mul_le_mul_of_nonneg_left _ M.discount_nonneg
    simpa only [rowL1_eq_one (M.nominal_prob i), one_mul] using abs_rowDot_le (M.nominal i) (v-w)

/-- A stationary policy induces a process with the next state as its observation. -/
def process (π : S → A) : Process S S where
  next _ j := j
  p s := M.nominal (s,π s)
  prob s := M.nominal_prob (s,π s)

variable [MeasurableSpace S] [MeasurableSingletonClass S]

def costToGo (π : S → A) (s : S) :=
  (M.process π).payoff M.discount (fun i => M.cost (i,π i)) s

/-- The fixed point is the expectation of the infinite sum along the policy's trajectories. -/
theorem costToGo_eq (π : S → A) : M.costToGo π = M.backup.value π := by
  let v := M.backup.value π
  let c := fun i => M.cost (i,π i)
  funext s
  have h := (M.process π).payoff_comparison M.discount_nonneg M.discount_lt_one s c v
    (G := ‖c‖) (B := ‖v‖) (fun i => by simpa using norm_le_pi_norm c i)
    (fun i => by simpa using norm_le_pi_norm v i)
  exact le_antisymm (h.1 (fun i => (congrFun (M.backup.value_fixed π).eq i).le))
    (h.2 (fun i => (congrFun (M.backup.value_fixed π).eq i).ge))

/-- Optimal costs are attained simultaneously from every start, including at ties. -/
theorem optimal_cost [Nonempty A] {π : S → A} (hπ : IsGreedy π M.backup.optimalQ) :
    M.costToGo π = greedyValues M.backup.optimalQ ∧ ∀ σ, M.costToGo π ≤ M.costToGo σ := by
  simp only [M.costToGo_eq, M.backup.greedy_optimal.2.2 π hπ, true_and]
  exact M.backup.greedy_optimal.2.1

end MDP
end
end Lemmata.RL
