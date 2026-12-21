module

public import Lemmata.RL.Selection
public import Mathlib.Probability.Martingale.BorelCantelli
public import Mathlib.Algebra.Order.Archimedean.IndicatorCard

@[expose] public section

namespace Lemmata.RL
open MeasureTheory Filter Function
open scoped Topology Classical
noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ}

section Recurrence
variable {I J : Type*} [MeasurableSpace I] [MeasurableSingletonClass I]
  [MeasurableSpace J] [MeasurableSingletonClass J] {p : I → J → ℝ}
  {V : ℕ → Ω → I} {X : ℕ → Ω → J}

/-- Every positive-probability observation occurs infinitely often on a
recurrent row, even when the visits depend on the past. -/
theorem VisitSampling.recurrent (h : VisitSampling μ ℱ p V X) (i : I) (j : J) (hp : 0 < p i j) :
    ∀ᵐ ω ∂μ, (∃ᶠ n in atTop, V n ω = i) → ∃ᶠ n in atTop, V n ω = i ∧ X n ω = j := by
  let A := fun n => {ω | V n ω = i}
  let B := fun n => {ω | X n ω = j}
  let D := fun n => A n ∩ B n
  let s : ℕ → Set Ω := Nat.rec ∅ (fun n _ => D n)
  have hA (n) : MeasurableSet[ℱ n] (A n) := h.selected n (measurableSet_singleton i)
  have hB (n) : MeasurableSet[ℱ (n+1)] (B n) := h.observed n (measurableSet_singleton j)
  have hs (n) : MeasurableSet[ℱ n] (s n) := by
    cases n with
    | zero => exact @MeasurableSet.empty Ω (ℱ 0)
    | succ n => exact (ℱ.mono n.le_succ _ (hA n)).inter (hB n)
  have he : ∀ᵐ ω ∂μ, ∀ n, μ[(s (n+1)).indicator (1 : Ω → ℝ) | ℱ n] ω =
      p i j * (A n).indicator (1 : Ω → ℝ) ω := by
    apply ae_all_iff.mpr
    intro n
    have hi : Integrable ((B n).indicator (1 : Ω → ℝ)) μ :=
      (integrable_const (1 : ℝ)).indicator (ℱ.le _ _ (hB n))
    change ∀ᵐ ω ∂μ, μ[(A n ∩ B n).indicator (1 : Ω → ℝ) | ℱ n] ω = _
    rw [← Set.indicator_indicator]
    filter_upwards [condExp_indicator hi (hA n), h.law n j] with ω hw hl
    rw [hw]
    by_cases hω : ω ∈ A n
    · have hV : V n ω = i := hω
      rw [Set.indicator_of_mem hω, Set.indicator_of_mem hω, Pi.one_apply, mul_one, ← hV]
      exact hl
    · simp [Set.indicator_of_notMem hω]
  filter_upwards [ae_mem_limsup_atTop_iff μ hs, he] with ω hω heω hv
  have ha : ω ∈ limsup A atTop := mem_limsup_iff_frequently_mem.mpr hv
  rw [Set.limsup_eq_tendsto_sum_indicator_atTop (zero_lt_one (α := ℝ))] at ha
  have hd : ω ∈ limsup s atTop := by
    apply hω.mpr
    simp_rw [heω, ← Finset.mul_sum]
    exact ha.const_mul_atTop hp
  rw [← limsup_nat_add s 1] at hd
  exact mem_limsup_iff_frequently_mem.mp hd

omit [MeasurableSingletonClass I] in
/-- Forgetting part of a finite observation pushes forward its conditional row law. -/
theorem VisitSampling.map [Fintype J] {K : Type*} [MeasurableSpace K] (h : VisitSampling μ ℱ p V X)
    (f : J → K) (q : I → K → ℝ) (hq : ∀ i k, (∑ j, if f j = k then p i j else 0) = q i k) :
    VisitSampling μ ℱ q V (fun n ω => f (X n ω)) := by
  refine ⟨h.selected, fun n => (measurable_of_finite f).comp (h.observed n), fun n k => ?_⟩
  let D := fun j => Set.indicator {ω | X n ω = j} (fun _ => (1:ℝ))
  let Y := fun j => if f j = k then D j else 0
  have hi (j) : Integrable (Y j) μ := by
    unfold Y
    split
    · exact (integrable_const _).indicator (ℱ.le _ _ (h.observed n (measurableSet_singleton j)))
    · exact integrable_zero _ _ _
  have he : Set.indicator {ω | f (X n ω) = k} (fun _ => (1:ℝ)) = ∑ j, Y j := by
    funext ω
    simp only [Finset.sum_apply]
    rw [Finset.sum_eq_single (X n ω)]
    · by_cases hf : f (X n ω) = k <;> simp [Y,D,hf]
    · intro j _ hj
      by_cases hf : f j = k <;> simp [Y,D,hf,Ne.symm hj]
    · simp
  rw [he]
  apply (condExp_finsetSum (fun j _ => hi j) (ℱ n)).trans
  have ht : ∀ᵐ ω ∂μ, ∀ j, μ[Y j | ℱ n] ω = if f j = k then p (V n ω) j else 0 := by
    apply ae_all_iff.mpr
    intro j
    by_cases hf : f j = k
    · simp only [Y, hf, ite_true]; exact h.law n j
    · simp [Y,hf]
  filter_upwards [ht] with ω hw
  simp only [Finset.sum_apply, hw, hq]

end Recurrence

end
end Lemmata.RL
