module

public import Lemmata.RLModelMismatch.Proof.Process
public import Lemmata.RLModelMismatch.Proof.Policy

@[expose] public section

namespace Lemmata.RLModelMismatch
open MeasureTheory
noncomputable section

/-- The state and countable memory are public. Use the clock for time-dependent
Markov policies or prepend the current state to a list for full state histories. -/
def advance {S K : Type*} (b : S × K → K) (h : S × K) (j : S) : S × K := (j, b h)

namespace Uncertainty
variable {S A : Type*} [Fintype S] {M : Simulator S A} (C : Uncertainty M)

/-- Feasible true transition rows may be chosen simultaneously (rectangularity). -/
abbrev Kernel := ∀ i : S × A, {p // p ∈ ((C.trueOffsets i).translate (M.nominal i)).carrier}

lemma kernel_prob (P : C.Kernel) (i : S × A) : IsProbabilityRow (P i).val := by
  obtain ⟨u, hu, he⟩ := (P i).property
  rw [← he]
  exact C.true_prob i u hu

/-- Nature can realize the support at every state-action pair in one stationary kernel. -/
theorem worst_kernel (v : StateValues S) :
    ∃ P : C.Kernel, ∀ i, ((C.trueOffsets i).translate (M.nominal i)).support v =
      rowDot (P i).val v := by
  choose p hp h using fun i => ((C.trueOffsets i).translate (M.nominal i)).exists_support v
  exact ⟨fun i => ⟨p i, hp i⟩, h⟩

lemma worst_rows (v : StateValues S) :
    ∃ P : C.Kernel, ∀ i, M.bellmanRows C.trueOffsets v i =
      M.cost i + M.discount * rowDot (P i).val v := by
  obtain ⟨P,hP⟩ := C.worst_kernel v
  exact ⟨P, fun i => by rw [Simulator.bellmanRows, hP]⟩

lemma kernel_le (v : StateValues S) (P : C.Kernel) (i) :
    M.cost i + M.discount * rowDot (P i).val v ≤ M.bellmanRows C.trueOffsets v i :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (((C.trueOffsets i).translate (M.nominal i)).dot_le_support v (P i).property) M.discount_nonneg)

variable {K : Type*} (b : S × K → K)

/-- Nature picks a kernel for the current memory. Its row is indexed by the
current state and the agent's action. Only true probability rows are used. -/
def play (π : S × K → A) (τ : K → C.Kernel) : Process (S × K) S where
  next := advance b
  p := fun h => (τ h.2 (h.1, π h)).val
  prob := fun _ => C.kernel_prob _ _

variable [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Expected discounted cost from any specified state and memory. -/
def game (π : S × K → A) (τ : K → C.Kernel) : S × K → ℝ :=
  (C.play b π τ).payoff M.discount (fun h => M.cost (h.1, π h))

variable [Fintype A] [Countable K]

lemma game_comparison (π : S × K → A) (τ : K → C.Kernel) (v : S × K → ℝ)
    {B : ℝ} (hb : ∀ i, |v i| ≤ B) :
    ((∀ h : S × K, M.cost (h.1, π h) + M.discount *
      rowDot (τ h.2 (h.1, π h)).val (v ∘ advance b h) ≤ v h) → C.game b π τ ≤ v) ∧
    ((∀ h : S × K, v h ≤ M.cost (h.1, π h) + M.discount *
      rowDot (τ h.2 (h.1, π h)).val (v ∘ advance b h)) → v ≤ C.game b π τ) := by
  let _ : MeasurableSpace (S × K) := ⊤
  have hg (h : S × K) : |M.cost (h.1, π h)| ≤ ‖M.cost‖ := norm_le_pi_norm M.cost _
  have hc := fun h => (C.play b π τ).payoff_comparison M.discount_nonneg M.discount_lt_one h
    (fun t => M.cost (t.1, π t)) v hg hb
  exact ⟨fun hu h => (hc h).1 hu, fun hl h => (hc h).2 hl⟩

/-- A stationary policy's true Bellman evaluation is its attained worst-case
expected discounted cost even against nature with memory. -/
theorem policy_trajectory (π : S → A) :
    ∃ P : C.Kernel, ∀ h : S × K,
      C.game b (π ∘ Prod.fst) (fun _ => P) h = C.policyValue π h.1 ∧
      ∀ τ, C.game b (π ∘ Prod.fst) τ h ≤ C.policyValue π h.1 := by
  let v : S × K → ℝ := C.policyValue π ∘ Prod.fst
  have hb (h) : |v h| ≤ ‖C.policyValue π‖ := norm_le_pi_norm (C.policyValue π) h.1
  obtain ⟨P, hp⟩ := C.worst_rows (C.policyValue π)
  have hu (τ) : C.game b (π ∘ Prod.fst) τ ≤ v := by
    apply (C.game_comparison b _ _ v hb).1
    intro h
    exact (C.kernel_le (C.policyValue π) (τ h.2) (h.1, π h.1)).trans
      (congrFun (C.policyValue_fixed π).eq h.1).le
  have hl : v ≤ C.game b (π ∘ Prod.fst) (fun _ => P) := by
    apply (C.game_comparison b _ _ v hb).2
    intro h
    exact ((congrFun (C.policyValue_fixed π).eq h.1).symm.trans (hp (h.1, π h.1))).le
  exact ⟨P, fun h => ⟨le_antisymm (hu _ h) (hl h), fun τ => hu τ h⟩⟩

/-- Prescribing only the first action gives the policy Q-table. One and the same
stationary worst-case kernel works for every prescribed first action. -/
theorem policyQ_trajectory [DecidableEq K] (k₀ : K) (hk : ∀ h, b h ≠ k₀) (π : S → A) :
    ∃ P : C.Kernel, ∀ s a,
      (let σ := fun h : S × K => if h.2 = k₀ then a else π h.1
       C.game b σ (fun _ => P) (s, k₀) = C.policyQ π (s,a) ∧
       ∀ τ, C.game b σ τ (s, k₀) ≤ C.policyQ π (s,a)) := by
  obtain ⟨P, hp⟩ := C.worst_rows (C.policyValue π)
  refine ⟨P, fun s a => ?_⟩
  let σ := fun h : S × K => if h.2 = k₀ then a else π h.1
  let v := fun h : S × K => C.policyQ π (h.1, σ h)
  have hb (h) : |v h| ≤ ‖C.policyQ π‖ := norm_le_pi_norm (C.policyQ π) (h.1, σ h)
  have he (h : S × K) : v ∘ advance b h = C.policyValue π := by
    funext j
    simpa [v, advance, σ, hk, policyQ, Simulator.bellmanPolicy] using
      congrFun (C.policyValue_fixed π).eq j
  have hu (τ) : C.game b σ τ ≤ v := by
    apply (C.game_comparison b _ _ v hb).1
    intro h
    rw [he]
    exact C.kernel_le _ _ _
  have hl : v ≤ C.game b σ (fun _ => P) := by
    apply (C.game_comparison b _ _ v hb).2
    intro h
    rw [he]
    exact (hp _).le
  have hx : v (s, k₀) = C.policyQ π (s,a) := by simp [v, σ]
  exact ⟨(le_antisymm (hu _ _) (hl _)).trans hx, fun τ => (hu τ _).trans hx.le⟩

variable [Nonempty A]

/-- A stationary saddle against all deterministic strategies using the specified
memory, from every start. Any greedy selector at the optimal true table works. -/
theorem trajectory_saddle {π : S → A} (hπ : IsGreedy π C.robustQ) :
    ∃ P : C.Kernel, ∀ h : S × K,
      (∀ τ, C.game b (π ∘ Prod.fst) τ h ≤ greedyValues C.robustQ h.1) ∧
      (∀ σ, greedyValues C.robustQ h.1 ≤ C.game b σ (fun _ => P) h) := by
  let v := greedyValues C.robustQ
  have hb (h : S × K) : |v h.1| ≤ ‖v‖ := norm_le_pi_norm v _
  obtain ⟨P, hp⟩ := C.worst_rows v
  obtain ⟨_, hu⟩ := C.policy_trajectory b π
  rw [C.greedy_policy_value C.robustQ_fixed hπ] at hu
  refine ⟨P, fun h => ⟨(hu h).2, fun σ => ?_⟩⟩
  apply (C.game_comparison b σ (fun _ => P) (v ∘ Prod.fst) hb).2 _ h
  intro t
  exact (greedyValues_le C.robustQ t.1 (σ t)).trans
    ((congrFun C.robustQ_fixed.eq (t.1, σ t)).symm.trans (hp (t.1, σ t))).le

end Uncertainty
end
end Lemmata.RLModelMismatch
