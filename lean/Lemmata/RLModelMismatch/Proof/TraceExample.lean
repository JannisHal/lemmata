module

public import Lemmata.RLModelMismatch.Proof.Policy
public import Lemmata.RLModelMismatch.Proof.Example

@[expose] public section

namespace Lemmata.RLModelMismatch.TraceExample
open Function Filter
open SignedExample (two nominal zeroRows support_zero)
noncomputable section

/-- The two simulator states are absorbing; only the first incurs cost. -/
def model : Simulator (Fin 2) Unit where
  discount := 3 / 4
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cost := fun i => two 1 0 i.1
  nominal := fun i => nominal i.1
  nominal_prob := SignedExample.model.nominal_prob

def offsets (r : ℝ) (hr : 0 ≤ r) : RowSet (Fin 2) where
  carrier := (fun u : ℝ => two u (-u)) '' Set.Icc (-(1 / 2)) r
  nonempty := ⟨_, 0, ⟨by norm_num, hr⟩, rfl⟩
  compact := isCompact_Icc.image (continuous_pi fun i => by
    by_cases h : i = 0 <;> simp [two, h] <;> fun_prop)

/-- At the high state the simplex clips the upper endpoint from 1/2 to 0. -/
def confidence : Uncertainty model where
  trueOffsets := fun i => if i.1 = 0 then offsets 0 le_rfl else zeroRows
  proxyOffsets := fun i => if i.1 = 0 then offsets (1/2) (by norm_num) else zeroRows
  true_subset_proxy := by
    intro i
    by_cases h : i.1 = 0
    · simp only [h, ite_true, offsets]
      exact Set.image_mono (Set.Icc_subset_Icc le_rfl (by norm_num))
    · simp [h]
  true_prob := by
    intro i p hp
    by_cases h : i.1 = 0
    · simp only [h, ite_true, offsets] at hp
      obtain ⟨u, ⟨hu, hu'⟩, rfl⟩ := hp
      constructor
      · intro j
        by_cases hj : j = 0 <;> norm_num [model, nominal, two, h, hj] <;> linarith
      · norm_num [Fin.sum_univ_two, model, nominal, two, h]
    · have he : p = 0 := by simpa [h, zeroRows] using hp
      rw [he, add_zero]; exact model.nominal_prob _

private lemma mismatch_one : confidence.MismatchBound 1 := by
  intro i y hy
  by_cases h : i.1 = 0
  · simp only [confidence, h, ite_true, offsets] at hy ⊢
    obtain ⟨u, ⟨hl, hu⟩, rfl⟩ := hy
    refine ⟨_, ⟨0, ⟨by norm_num, le_rfl⟩, rfl⟩, ?_⟩
    norm_num [rowL1, Fin.sum_univ_two, two]
    linarith [abs_le.mpr ⟨hl, hu⟩]
  · exact ⟨y, by simpa [confidence, h] using hy, by simp [rowL1]⟩

private lemma exact_beta : confidence.beta = 1 := by
  apply le_antisymm
  · apply Finset.sup'_le
    exact fun i _ => (RowSet.mismatchBound_iff _ _ _).mp (mismatch_one i)
  · have h := confidence.mismatchBound_beta (0, ()) (two (1/2) (-(1/2)))
      (by exact ⟨1/2, ⟨by norm_num, le_rfl⟩, rfl⟩)
    obtain ⟨_, ⟨u, ⟨_, hu⟩, rfl⟩, he⟩ := h
    norm_num [rowL1, Fin.sum_univ_two, two] at he
    linarith [le_abs_self (1/2-u), neg_le_abs (-(1/2)+u)]

private lemma support {r x : ℝ} (hr : 0 ≤ r) (hx : 0 ≤ x) :
    (offsets r hr).support (two x 0) = r * x := by
  apply le_antisymm
  · apply RowSet.support_le
    rintro _ ⟨u, ⟨_, hu⟩, rfl⟩
    simpa [rowDot, Fin.sum_univ_two, two] using mul_le_mul_of_nonneg_right hu hx
  · have h := (offsets r hr).dot_le_support (two x 0) (p := two r (-r))
      ⟨r, ⟨by linarith, le_rfl⟩, rfl⟩
    norm_num [rowDot, Fin.sum_univ_two, two] at h
    exact h

def π : Fin 2 → Unit := fun _ => ()

def target (x : ℝ) : ℝ := model.bellmanPolicy confidence.proxyOffsets π (two x 0) 0

private lemma residual {x : ℝ} (hx : 0 ≤ x) : target x - x = 1 + x / 8 := by
  unfold target Simulator.bellmanPolicy
  rw [Simulator.bellmanRows_apply]
  have he := support (r := 1/2) (by norm_num) hx
  rw [show confidence.proxyOffsets (0, π 0) = offsets (1/2) (by norm_num) from rfl, he]
  norm_num [model, rowDot, Fin.sum_univ_two, nominal, two]
  ring

/-- The true value is finite. Both the single-sample weight 1/4 and the printed
geometric specialization at λ=1/4 pass the paper's smallness test. -/
theorem printed_test : confidence.beta = 1 ∧ confidence.policyValue π = two 4 0 ∧
    model.discount * (1 + 1/4 * confidence.beta) < 1 ∧
    model.discount * (1 + (model.discount / 4) / (1 - model.discount / 4) * confidence.beta) < 1 ∧
    ∀ x : ℝ, 0 ≤ x → target x - x = 1 + x / 8 ∧
      model.bellmanPolicy confidence.proxyOffsets π (two x 0) 1 = 0 := by
  refine ⟨exact_beta, ?_, by rw [exact_beta]; norm_num [model],
    by rw [exact_beta]; norm_num [model], fun x hx => ⟨residual hx, ?_⟩⟩
  · symm
    apply (confidence.true_policy_contracting π).fixedPoint_unique
    funext i
    unfold Simulator.bellmanPolicy
    rw [Simulator.bellmanRows_apply]
    by_cases hi : i = 0
    · subst i
      rw [show confidence.trueOffsets (0, π 0) = offsets 0 le_rfl from rfl,
        support _ (by norm_num)]
      norm_num [model, nominal, rowDot, Fin.sum_univ_two, two]
    · norm_num [confidence, model, nominal, rowDot, Fin.sum_univ_two, two, hi, support_zero]
  · unfold Simulator.bellmanPolicy
    rw [Simulator.bellmanRows_apply]
    norm_num [confidence, model, rowDot, Fin.sum_univ_two, nominal, two, support_zero]

/-- The high-state iterate. A constant z=1/4 corresponds to one transition per
rollout; at this absorbing state the forward geometric sum gives z=16/13. -/
def run (γ z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n+1 => let x := run γ z n; x + γ n * z n * (target x - x)

/-- Counterexample to Theorem 3.9: the sampled and mean targets coincide here.
The high-state value goes to infinity for every nonsummable nonnegative step sequence. -/
theorem divergence (γ z : ℕ → ℝ) (hγ : ∀ n, 0 ≤ γ n) (hz : ∀ n, 1/4 ≤ z n)
    (hs : Tendsto (fun n => ∑ i ∈ Finset.range n, γ i) atTop atTop) :
    Tendsto (run γ z) atTop atTop := by
  have h : ∀ n, (∑ i ∈ Finset.range n, γ i) ≤ 4 * run γ z n := by
    intro n
    induction n with
    | zero => simp [run]
    | succ n ih =>
      have hn : 0 ≤ run γ z n := by
        linarith [Finset.sum_nonneg (s := Finset.range n) (fun i _ => hγ i)]
      have ht := mul_le_mul_of_nonneg_left (hz n) (hγ n)
      have hp : 0 ≤ γ n * z n := le_trans (mul_nonneg (hγ n) (by norm_num)) ht
      rw [Finset.sum_range_succ, run, residual hn]
      linarith only [ih, ht, mul_nonneg hp hn]
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_atTop.1 hs (4*b)] with n hn
  linarith only [hn, h n]

end
end Lemmata.RLModelMismatch.TraceExample
