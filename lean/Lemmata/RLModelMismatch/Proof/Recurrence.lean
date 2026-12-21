module

public import Lemmata.RLModelMismatch.Proof.VisitQ
public import Mathlib.Probability.Martingale.BorelCantelli
public import Mathlib.Algebra.Order.Archimedean.IndicatorCard

@[expose] public section

namespace Lemmata.RLModelMismatch
open MeasureTheory Filter Function
open scoped Topology Classical
noncomputable section

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ}

namespace VisitSampling
export Lemmata.RL.VisitSampling (map recurrent)
end VisitSampling

namespace Simulator
variable {S A : Type*} [Fintype S] [Fintype A] [Nonempty A] (M : Simulator S A)

/-- There is no nonempty proper subset of states closed under all nominal
actions. Neither individual policies nor transition matrices need be irreducible. -/
def Communicating : Prop := ∀ D : Set S, D.Nonempty →
  (∀ s ∈ D, ∀ a t, 0 < M.nominal (s,a) t → t ∈ D) → D = Set.univ

variable [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A] {V : ℕ → Ω → S × A} {Y : ℕ → Ω → S × Bool × A} {δ : ℝ}

/-- The state component of the exploratory observation has the nominal conditional law. -/
lemma state_sampling (h : VisitSampling μ ℱ (M.sarsaLaw δ) V Y) :
    VisitSampling μ ℱ M.nominal V (fun n ω => (Y n ω).1) := by
  apply h.map Prod.fst
  intro i s
  rw [Fintype.sum_prod_type, Finset.sum_eq_single s]
  · simp only [Fintype.sum_prod_type, Fintype.sum_bool, sarsaLaw, Bool.false_eq_true,
      ite_true, ite_false, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hn : (Fintype.card A : ℝ) ≠ 0 := by positivity
    field_simp; ring
  · intro j _ hj; simp [hj]
  · simp

/-- On a communicating nominal model, honoring all exploratory proposals drives
every local clock to infinity. Nonexploring choices are arbitrary. -/
theorem exploration_visits (hc : M.Communicating) (hd : 0 < δ)
    (h : VisitSampling μ ℱ (M.sarsaLaw δ) V Y)
    (hnext : ∀ n ω, (Y n ω).2.1 = true → V (n+1) ω = ((Y n ω).1,(Y n ω).2.2)) :
    ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => visits V n ω i) atTop atTop := by
  have hrec : ∀ᵐ ω ∂μ, ∀ i t a, 0 < M.nominal i t → (∃ᶠ n in atTop, V n ω = i) →
      ∃ᶠ n in atTop, V n ω = (t,a) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun t => ae_all_iff.mpr fun a => ?_
    by_cases hp : 0 < M.nominal i t
    · have hp' : 0 < M.sarsaLaw δ i (t,true,a) := by
        simp only [sarsaLaw, ite_true]; positivity
      filter_upwards [h.recurrent i (t,true,a) hp'] with ω hω _ hi
      rw [frequently_atTop]
      intro N
      obtain ⟨n, hn, _, hy⟩ := frequently_atTop.mp (hω hi) N
      exact ⟨n+1, Nat.le_succ_of_le hn, by simpa [hy] using hnext n ω (by rw [hy])⟩
    · exact Eventually.of_forall fun _ h' => (hp h').elim
  filter_upwards [hrec] with ω hw
  have hf : ∃ᶠ n in atTop, ∃ i, V n ω = i := (Eventually.of_forall fun n => ⟨V n ω,rfl⟩).frequently
  obtain ⟨i,hi⟩ := frequently_exists.mp hf
  let D := {s : S | ∀ a, ∃ᶠ n in atTop, V n ω = (s,a)}
  have hD : D.Nonempty := by
    obtain ⟨t,ht⟩ : ∃ t, 0 < M.nominal i t := by
      by_contra! hle
      have hm := Finset.sum_nonpos (s := Finset.univ) (fun j _ => hle j)
      rw [(M.nominal_prob i).2] at hm
      exact zero_lt_one.not_ge hm
    exact ⟨t,fun a => hw i t a ht hi⟩
  have hall := hc D hD (fun s hs a t ht b => hw (s,a) t b ht (hs a))
  intro j
  have hj : j.1 ∈ D := hall.symm ▸ Set.mem_univ _
  exact visits_tendsto ω j (frequently_atTop.mp (hj j.2))

end Simulator
end
end Lemmata.RLModelMismatch
