module

public import Lemmata.RLModelMismatch.Proof.Visit
public import Lemmata.RLModelMismatch.Proof.SampledSarsa
public import Lemmata.RLModelMismatch.Proof.Independent

@[expose] public section

namespace Lemmata.RLModelMismatch
open MeasureTheory Filter Function
open scoped Topology Classical
noncomputable section

section Selection
variable {I J Ω : Type*} [Fintype I] [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]
  [MeasurableSpace I] [MeasurableSingletonClass I] [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {p : I → J → ℝ}
  {V : ℕ → Ω → I} {X : ℕ → Ω → I → J}

omit [Fintype J] in
/-- Revealing only the predictably selected coordinate of a table of fresh
samples preserves the required conditional law. -/
theorem RowSampling.select (hX : RowSampling μ ℱ p X) (hV : ∀ n, Measurable[ℱ n] (V n)) :
    VisitSampling μ ℱ p V (fun n ω => X n ω (V n ω)) := by
  have hm (n) : Measurable[ℱ (n+1)] (fun ω => X n ω (V n ω)) := by
    have he : @Measurable (Ω × I) J (@Prod.instMeasurableSpace _ _ (ℱ (n+1)) _)
        _ (fun x => X n x.1 x.2) := measurable_from_prod_countable_left (hX.observed n)
    exact he.comp (measurable_id.prodMk ((hV n).mono (ℱ.mono n.le_succ) le_rfl))
  refine ⟨hV,hm,fun n j => ?_⟩
  let D := fun f : Ω → J => Set.indicator {ω | f ω = j} (fun _ => (1:ℝ))
  let Y := fun ω => X n ω (V n ω)
  have hi (f : Ω → J) (hf : Measurable[ℱ (n+1)] f) : Integrable (D f) μ :=
    (integrable_const _).indicator (ℱ.le _ _ (hf (measurableSet_singleton j)))
  have he : ∀ᵐ ω ∂μ, ∀ i, V n ω = i → μ[D Y | ℱ n] ω = p i j := by
    apply ae_all_iff.mpr
    intro i
    let Z := fun ω => X n ω i
    let A := {ω | V n ω = i}
    have hA : MeasurableSet[ℱ n] A := hV n (measurableSet_singleton i)
    have hAZ : A.indicator (D Y) = A.indicator (D Z) := by
      funext ω
      by_cases hw : ω ∈ A
      · have ht : V n ω = i := hw
        simp [D, Set.indicator, Y, Z, ht]
      · simp [Set.indicator_of_notMem hw]
    have heq := condExp_indicator (hi _ (hm n)) hA
    rw [hAZ] at heq
    filter_upwards [heq.symm.trans (condExp_indicator (hi Z (hX.observed n i)) hA), hX.law n i j]
      with ω hw heω
    intro ha
    rw [Set.indicator_of_mem (show ω ∈ A from ha), Set.indicator_of_mem (show ω ∈ A from ha)] at hw
    exact hw.trans heω
  filter_upwards [he] with ω hw using hw _ rfl

omit [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I] mΩ in
/-- Unboundedly late visits, not a positive asymptotic frequency, suffice. -/
theorem visits_tendsto (ω : Ω) (i : I) (h : ∀ N, ∃ n ≥ N, V n ω = i) :
    Tendsto (fun n => visits V n ω i) atTop atTop := by
  have hm : Monotone (fun n => visits V n ω i) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [visits]; split <;> omega
  apply tendsto_atTop.2
  intro b
  induction b with
  | zero => exact Eventually.of_forall fun _ => Nat.zero_le _
  | succ b ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.mp ih
    obtain ⟨n,hn,he⟩ := h N
    filter_upwards [eventually_ge_atTop (n+1)] with m hmn
    apply le_trans _ (hm hmn)
    change b + 1 ≤ visits V (n+1) ω i
    simp only [visits, he, ite_true]
    exact Nat.succ_le_succ (hN n hn)

end Selection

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
