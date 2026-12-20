module

public import Lemmata.RLModelMismatch.Proof.FiniteSampling
public import Mathlib.Analysis.PSeries
public import Mathlib.Probability.ConditionalExpectation
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

@[expose] public section

namespace Lemmata.RLModelMismatch
open MeasureTheory ProbabilityTheory Filter
noncomputable section

variable {I J : Type*} [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J]

/-- A concrete step sequence for the independent sampling examples. -/
lemma RobbinsMonro.harmonic : RobbinsMonro (fun n => 1 / (n + 1 : ℝ)) := by
  refine ⟨fun _ => by positivity, Real.tendsto_sum_range_one_div_nat_succ_atTop, ?_⟩
  have hs := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2))
  simpa [div_pow] using hs

def rowPMF (p : J → ℝ) (hp : IsProbabilityRow p) : PMF J :=
  PMF.ofFintype (fun j => ENNReal.ofReal (p j)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hp.1 j), hp.2, ENNReal.ofReal_one])

/-- The probability law of independent draws for every time and coordinate. -/
def productLaw (p : I → J → ℝ) (hp : ∀ i, IsProbabilityRow (p i)) : Measure (ℕ × I → J) :=
  Measure.infinitePi fun t : ℕ × I => (rowPMF (p t.2) (hp t.2)).toMeasure

instance productLaw_probability (p : I → J → ℝ) (hp : ∀ i, IsProbabilityRow (p i)) :
    IsProbabilityMeasure (productLaw p hp) := by unfold productLaw; infer_instance

/-- Before step n, only draws with strictly smaller time indices are observed. -/
def pastDraws (I J : Type*) [MeasurableSpace J] :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ × I → J)) where
  seq n := ⨆ t ∈ {t : ℕ × I | t.1 < n}, MeasurableSpace.comap (fun ω : ℕ × I → J => ω t) inferInstance
  mono' _ _ h := biSup_mono fun _ ht => lt_of_lt_of_le ht h
  le' _ := iSup₂_le fun t _ => (measurable_pi_apply t).comap_le

/-- Every finite row model admits a concrete population of independent observations
satisfying the conditional law used by the stochastic convergence theorems. -/
theorem product_sampling (p : I → J → ℝ) (hp : ∀ i, IsProbabilityRow (p i)) :
    iIndepFun (fun t (ω : ℕ × I → J) => ω t) (productLaw p hp) ∧
      RowSampling (productLaw p hp) (pastDraws I J) p (fun n ω i => ω (n,i)) := by
  let X := fun t (ω : ℕ × I → J) => ω t
  let μ := productLaw p hp
  let m := fun t => MeasurableSpace.comap (X t) inferInstance
  have hm (t) : m t ≤ (inferInstance : MeasurableSpace (ℕ × I → J)) :=
    (measurable_pi_apply t).comap_le
  have hi : iIndepFun X μ := iIndepFun_infinitePi (X := fun _ j => j) (fun _ => measurable_id)
  refine ⟨hi, ⟨?_, ?_⟩⟩
  · intro n i
    apply Measurable.of_comap_le
    exact le_iSup₂_of_le (n, i) (show (n, i) ∈ {t : ℕ × I | t.1 < n+1} from n.lt_succ_self) le_rfl
  · intro n i j
    have hind : Indep (m (n,i)) (pastDraws I J n) μ := by
      suffices Indep (⨆ k ∈ ({(n,i)} : Set (ℕ × I)), m k)
          (⨆ k ∈ {t : ℕ × I | t.1 < n}, m k) μ by rwa [iSup_singleton] at this
      exact indep_iSup_of_disjoint hm hi (by simp)
    let A := {ω : ℕ × I → J | ω (n,i) = j}
    have hA : MeasurableSet[m (n,i)] A := ⟨{j}, measurableSet_singleton _, rfl⟩
    have hreal : μ.real A = p i j := by
      have he : μ A = (rowPMF (p i) (hp i)).toMeasure {j} := by
        change μ ((X (n,i)) ⁻¹' {j}) = _
        rw [← Measure.map_apply (measurable_pi_apply _) (measurableSet_singleton _)]
        exact congrArg (fun ν : Measure J => ν {j}) (Measure.infinitePi_map_eval
          (fun t : ℕ × I => (rowPMF (p t.2) (hp t.2)).toMeasure) (n,i))
      rw [Measure.real, he, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        rowPMF, PMF.ofFintype_apply, ENNReal.toReal_ofReal ((hp i).1 j)]
    have hsm : StronglyMeasurable[m (n,i)] (A.indicator (fun _ => (1 : ℝ))) :=
      stronglyMeasurable_const.indicator hA
    apply (condExp_indep_eq (hm (n,i)) ((pastDraws I J).le n) hsm hind).trans
    rw [integral_indicator_const _ (hm (n,i) A hA), smul_eq_mul, mul_one, hreal]

end
end Lemmata.RLModelMismatch
