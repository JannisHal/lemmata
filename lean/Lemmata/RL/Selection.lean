module

public import Lemmata.RL.Visit
public import Lemmata.RL.Independent

@[expose] public section

namespace Lemmata.RL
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

namespace FiniteOracle
variable {I J : Type*} [Fintype I] [Fintype J] (O : FiniteOracle I J)
  (a : I → ℕ → ℝ) (q₀ : I → ℝ) (i₀ : I) (next : (I → ℝ) → I → J → I)

/-- Each step reads just the current row. The next row may depend on the
observation and the entire pre-update table. -/
def feedback : ℕ → (ℕ × I → J) → I × (I → ℕ) × (I → ℝ)
  | 0, _ => (i₀, fun _ => 0, q₀)
  | n+1, ω =>
    let (i,c,q) := feedback n ω
    let j := ω (n,i)
    (next q i j, fun r => if i = r then c r + 1 else c r,
      fun r => if i = r then (1 - a r (c r)) * q r + a r (c r) * O.target q r j else q r)

def row (n : ℕ) (ω : ℕ × I → J) := (O.feedback a q₀ i₀ next n ω).1

def draw (n : ℕ) (ω : ℕ × I → J) := ω (n,O.row a q₀ i₀ next n ω)

lemma feedback_eq (n : ℕ) (ω : ℕ × I → J) :
    (O.feedback a q₀ i₀ next n ω).2 = (visits (O.row a q₀ i₀ next) n ω,
      O.visitRun a q₀ (O.row a q₀ i₀ next) (O.draw a q₀ i₀ next) n ω) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hc := congrArg Prod.fst ih
    have hq := congrArg Prod.snd ih
    dsimp only at hc hq
    have hr : (O.feedback a q₀ i₀ next n ω).1 = O.row a q₀ i₀ next n ω := rfl
    apply Prod.ext
    · funext i; simp only [feedback, visits, hc, hr]
    · funext i
      by_cases h : O.row a q₀ i₀ next n ω = i <;>
        simp [feedback, visitRun, visitStep, hc, hq, draw, hr, h]

lemma row_next (n : ℕ) (ω : ℕ × I → J) :
    O.row a q₀ i₀ next (n+1) ω = next
      (O.visitRun a q₀ (O.row a q₀ i₀ next) (O.draw a q₀ i₀ next) n ω)
      (O.row a q₀ i₀ next n ω) (O.draw a q₀ i₀ next n ω) := by
  simp only [row, feedback, feedback_eq, draw]

variable [MeasurableSpace J] [MeasurableSingletonClass J]
  [MeasurableSpace I] [MeasurableSingletonClass I]

/-- Feedback is predictable under the product law, so its selected samples have
exactly the conditional distribution used in the convergence theorem. -/
theorem feedback_sampling : VisitSampling (productLaw O.p O.prob) (pastDraws I J) O.p
    (O.row a q₀ i₀ next) (O.draw a q₀ i₀ next) := by
  have h := (product_sampling O.p O.prob).2
  apply h.select
  intro n
  let past := fun m (ω : ℕ × I → J) (t : Fin m) (i : I) => ω (t,i)
  have he (m : ℕ) (ω ω') (hp : past m ω = past m ω') :
      O.feedback a q₀ i₀ next m ω = O.feedback a q₀ i₀ next m ω' := by
    induction m with
    | zero => rfl
    | succ m ih =>
      have h₀ : past m ω = past m ω' := funext fun t => congrFun hp t.castSucc
      have h₁ (i : I) : ω (m,i) = ω' (m,i) := congrFun (congrFun hp (Fin.last m)) i
      simp only [feedback, ih h₀, h₁]
  have hm : Measurable[pastDraws I J n] (past n) := by
    refine @Measurable.of_eval _ _ _ (pastDraws I J n) _ _ fun t => ?_
    refine @Measurable.of_eval _ _ _ (pastDraws I J n) _ _ fun i => ?_
    exact (h.observed t i).mono ((pastDraws I J).mono t.isLt) le_rfl
  have hf : (O.row a q₀ i₀ next n).FactorsThrough (past n) :=
    fun _ _ ht => congrArg Prod.fst (he n _ _ ht)
  have : Nonempty I := ⟨i₀⟩
  obtain ⟨G,hG⟩ := (factorsThrough_iff _).mp hf
  rw [hG]; exact (measurable_of_finite G).comp hm

end FiniteOracle

end
end Lemmata.RL
