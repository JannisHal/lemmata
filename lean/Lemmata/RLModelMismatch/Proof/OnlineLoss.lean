module

public import Lemmata.RLModelMismatch.Proof.Online
public import Lemmata.RLModelMismatch.Proof.ExplorationLoss
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Lemmata.RLModelMismatch.OnlineLoss
open MeasureTheory Filter
open Function (IsFixedPt)
open SignedExample (two nominal zeroRows support_zero)
open ExplorationLoss (selector)
open scoped Topology
noncomputable section

/-- The same costs as in `ExplorationLoss`, but now both actions at state one
return to zero. A single exploratory trajectory can cover the entire table. -/
def model (δ : ℝ) : Simulator (Fin 2) Bool where
  discount := 1/4
  discount_nonneg := by norm_num
  discount_lt_one := by norm_num
  cost := (ExplorationLoss.model δ).cost
  nominal := fun i => nominal (if i = (0,false) then 1 else 0)
  nominal_prob := fun i => SignedExample.model.nominal_prob ((if i = (0,false) then 1 else 0), ())

def exactModel (δ : ℝ) : Uncertainty (model δ) where
  trueOffsets := fun _ => zeroRows
  proxyOffsets := fun _ => zeroRows
  true_subset_proxy := fun _ => Set.Subset.rfl
  true_prob := by
    intro i p hp
    have he : p = 0 := hp
    rw [he, add_zero]
    exact (model δ).nominal_prob _

lemma communicating (δ : ℝ) : (model δ).Communicating := by
  rintro D ⟨s,hs⟩ hD
  have h₀ : (0 : Fin 2) ∈ D := hD s hs true 0 (by norm_num [model, nominal, two])
  have h₁ : (1 : Fin 2) ∈ D := hD 0 h₀ false 1 (by norm_num [model, nominal, two])
  exact Set.eq_univ_of_forall fun t => by fin_cases t <;> assumption

def u (δ : ℝ) := δ * (2 + δ) / (12 * (8 + δ))
def v (δ : ℝ) := (u δ + δ/2) / 4

def limitTable (δ : ℝ) : QTable (Fin 2) Bool :=
  fun i => if i = (0,false) then v δ else (model δ).cost i + u δ

private lemma strict {δ : ℝ} (hd : 0 < δ) : δ/16 + u δ < v δ := by
  have he : v δ - (δ/16 + u δ) = 3*δ / (8 * (8+δ)) := by
    unfold v u; field_simp; ring
  exact sub_pos.mp (he.symm ▸ (by positivity : 0 < 3*δ / (8 * (8+δ))))

private lemma greedy {δ : ℝ} (hd : 0 < δ) :
    greedyValues (limitTable δ) = two (δ/16 + u δ) (u δ) ∧
    ∀ π, IsGreedy π (limitTable δ) → π = selector := by
  have hs (s : Fin 2) : limitTable δ (s,selector s) < limitTable δ (s,!(selector s)) := by
    fin_cases s <;> norm_num [limitTable, model, ExplorationLoss.model, selector, two, strict hd]
  have he (s : Fin 2) {a} (ha : limitTable δ (s,a) = greedyValues (limitTable δ) s) : a = selector s := by
    by_contra h
    have hn : a = !(selector s) := by
      cases a <;> cases ht : selector s <;> simp_all only [Bool.not_true, Bool.not_false, not_true_eq_false]
    rw [hn] at ha
    exact (hs s).not_ge (ha.trans_le (greedyValues_le _ _ _))
  refine ⟨?_,fun π hπ => funext fun s => he s (hπ s)⟩
  funext s
  obtain ⟨a,ha⟩ := exists_greedy_action (limitTable δ) s
  rw [← ha, he s ha]
  fin_cases s <;> simp [limitTable, selector, model, ExplorationLoss.model, two]

private lemma fixed {δ : ℝ} (hd : 0 < δ) :
    IsFixedPt ((model δ).sarsaMean (exactModel δ).proxyOffsets δ) (limitTable δ) := by
  funext i
  obtain ⟨s,a⟩ := i
  rw [Simulator.sarsaMean, Pi.add_apply, Simulator.bellmanQ, Simulator.bellmanRows_apply]
  fin_cases s <;> cases a <;>
    norm_num [exactModel, model, ExplorationLoss.model, support_zero, rowDot, Fin.sum_univ_two,
      nominal, two, explorationGap, (greedy hd).1, limitTable, v, u] <;> field_simp <;> ring

private lemma mismatch (δ) : (exactModel δ).MismatchBound 0 :=
  fun _ p hp => ⟨p,hp,by simp [rowL1]⟩

private lemma value (δ) : (exactModel δ).policyValue selector = two (δ/12) (δ/48) := by
  symm
  apply ((exactModel δ).true_policy_contracting selector).fixedPoint_unique
  funext s
  fin_cases s <;> norm_num [Simulator.bellmanPolicy, Simulator.bellmanRows_apply,
    exactModel, model, ExplorationLoss.model, support_zero, rowDot, Fin.sum_univ_two,
    nominal, two, selector] <;> ring

/-- The communicating model has the same strict reversal and the same exact
positive Q-loss, despite the return transition. -/
theorem policy_gap {δ : ℝ} (hd : 0 < δ) (hd₁ : δ ≤ 1) : (
    let C := exactModel δ
    (model δ).Communicating ∧ C.beta = 0 ∧ C.robustQ = (model δ).cost ∧ ‖C.robustQ‖ = 1 ∧
    IsFixedPt ((model δ).sarsaMean C.proxyOffsets δ) (limitTable δ) ∧
    (∀ π, IsGreedy π (limitTable δ) → π = selector) ∧
    C.policyValue selector 0 - greedyValues C.robustQ 0 = δ/12 ∧
    ‖C.policyQ selector - C.robustQ‖ = δ/48) := by
  have hm : greedyValues (model δ).cost = 0 := by
    funext s
    refine le_antisymm (greedyValues_le _ _ false) ?_
    obtain ⟨a,ha⟩ := exists_greedy_action (model δ).cost s
    rw [← ha, Pi.zero_apply]
    fin_cases s <;> cases a <;> simp [model, ExplorationLoss.model, two]
    positivity
  have ho : (exactModel δ).robustQ = (model δ).cost := by
    symm
    apply (exactModel δ).true_q_contracting.fixedPoint_unique
    funext i
    simp [Simulator.bellmanQ, hm, Simulator.bellmanRows_apply, exactModel, support_zero, rowDot]
  obtain ⟨_,he,hn,_⟩ := ExplorationLoss.policy_gap hd hd₁
  refine ⟨communicating δ, (exactModel δ).beta_zero_iff.mpr (fun _ => rfl), ho,
    by rw [ho]; exact he ▸ hn, fixed hd, (greedy hd).2, ?_, ?_⟩
  · rw [value, ho, hm]; simp [two]
  have he' (i) : ((exactModel δ).policyQ selector - (exactModel δ).robustQ) i =
      if i = (0,false) then δ/192 else δ/48 := by
    rw [Pi.sub_apply, Uncertainty.policyQ, value, ho, Simulator.bellmanRows_apply]
    by_cases h : i = (0,false) <;> norm_num [exactModel, model, two, h, rowDot,
      Fin.sum_univ_two, nominal, support_zero] <;> ring
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [he', Real.norm_eq_abs]
    split <;> rw [abs_of_pos (by positivity)]
    linarith
  · simpa [he', abs_of_pos hd] using
      norm_le_pi_norm ((exactModel δ).policyQ selector - (exactModel δ).robustQ) (0, true)

/-- Starting both tables at zero and using local harmonic steps, SARSA and
Q-learning eventually prescribe different actions on the very same data. -/
theorem online_separation {δ : ℝ} (hd : 0 < δ) (hd₁ : δ ≤ 1) (i₀ : Fin 2 × Bool) : (
    let C := exactModel δ
    let M := model δ
    let μ := productLaw (M.sarsaLaw δ) (M.sarsaLaw_prob hd.le hd₁)
    let a := fun (_ : Fin 2 × Bool) (n : ℕ) => 1 / (n + 1 : ℝ)
    let q := M.onlineQ C.proxyOffsets hd.le hd₁ a 0 i₀
    let r := M.onlineSarsa C.proxyOffsets hd.le hd₁ a 0 i₀
    ∀ᵐ ω ∂μ, Tendsto (fun n => q n ω) atTop (𝓝 C.robustQ) ∧
      Tendsto (fun n => r n ω) atTop (𝓝 (limitTable δ)) ∧
      ∀ᶠ n in atTop, ∀ π σ, IsGreedy π (q n ω) → IsGreedy σ (r n ω) →
        π 0 = false ∧ C.policyQ π = C.robustQ ∧ σ = selector ∧
        C.policyValue σ 0 - greedyValues C.robustQ 0 = δ/12 ∧ ‖C.policyQ σ - C.robustQ‖ = δ/48) := by
  let C := exactModel δ
  have hk : (model δ).discount * (1 + 0 + 2 * δ) < 1 := by
    change (1/4 : ℝ) * (1 + 0 + 2 * δ) < 1; linarith
  have hk' : (model δ).discount * (1 + 0) < 1 := by norm_num [model]
  obtain ⟨hc,_,ho,_,hf,hg,hl⟩ := policy_gap hd hd₁
  have hq := C.online_q_limit hd hd₁ hc (fun _ => RobbinsMonro.harmonic) 0 i₀ le_rfl (mismatch δ) hk'
  obtain ⟨x,hx,_,hr⟩ := C.online_sarsa_limit hd hd₁ hc (fun _ => RobbinsMonro.harmonic) 0 i₀ le_rfl
    (mismatch δ) hk
  have hp := C.sarsa_contraction le_rfl (mismatch δ) hd.le hk
  have he := (hp.fixedPoint_unique hx).trans (hp.fixedPoint_unique hf).symm
  have hb := C.proxy_bias le_rfl (mismatch δ) hk' C.robustQ_fixed (C.proxyQ_fixed le_rfl (mismatch δ) hk')
  have hv := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using hb :
    ‖C.proxyQ le_rfl (mismatch δ) hk' - C.robustQ‖ ≤ 0))
  filter_upwards [hq,hr] with ω hw hw'
  refine ⟨hv ▸ hw.1, he ▸ hw'.1, ?_⟩
  filter_upwards [hw.2,hw'.2] with n hn hn'
  intro π σ hπ hσ
  have hgreedy : IsGreedy π C.robustQ := hv ▸ (hn π hπ).1
  have hsub := (hg σ) (he ▸ (hn' σ hσ).1)
  refine ⟨?_,sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa using (hn π hπ).2.2)), hsub,
    hsub.symm ▸ hl⟩
  have hcmp := (hgreedy 0).trans_le (greedyValues_le _ _ false)
  change (exactModel δ).robustQ _ ≤ (exactModel δ).robustQ _ at hcmp
  rw [ho] at hcmp
  cases h : π 0
  · rfl
  · rw [h] at hcmp
    norm_num [model, ExplorationLoss.model, two] at hcmp
    linarith

end
end Lemmata.RLModelMismatch.OnlineLoss
