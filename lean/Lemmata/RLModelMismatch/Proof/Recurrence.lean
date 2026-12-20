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
