module

public import Lemmata.RLModelMismatch.Proof.EpisodeLimit

@[expose] public section

namespace Lemmata.RLModelMismatch
open Lemmata.RL MeasureTheory Function Filter
open scoped Topology Classical
noncomputable section

variable {S A J : Type*} [Fintype S] [Fintype J] {M : Simulator S A} {π : S → A} {r L : ℝ}

namespace Rollout
variable (R : Rollout M π J)

def addVisit (t : ℕ) (i : S) (j : J) : ℝ := if t < R.stop j ∧ R.state t j = i then 1 else 0

def historyWeight (restart : Bool) (r : ℝ) : ℕ → S → J → ℝ
  | 0, _, _ => 0
  | t+1, i, j =>
    if t+1 < R.stop j ∧ ¬(restart = true ∧ R.state (t+1) j = i) then
      M.discount*r*(R.addVisit t i j + historyWeight restart r t i j)
    else 0

lemma known (restart : Bool) (t : ℕ) (i : S) (j k : J)
    (h : ∀ l ≤ t, R.state l j = R.state l k) : R.addVisit t i j = R.addVisit t i k ∧
      R.historyWeight restart r t i j = R.historyWeight restart r t i k := by
  induction t with
  | zero => simp only [addVisit,R.stopping 0 j k h,h 0 le_rfl,historyWeight,and_self]
  | succ t ih =>
    obtain ⟨ha,hb⟩ := ih (fun l hl => h _ (Nat.le_succ_of_le hl))
    constructor
    · simp only [addVisit,R.stopping _ j k h,h _ le_rfl]
    · rw [historyWeight,historyWeight,ha,hb,h _ le_rfl]
      simp only [R.stopping _ j k h]

lemma positive (restart : Bool) (hr : 0 ≤ r) (t i j) :
    0 ≤ R.addVisit t i j ∧ 0 ≤ R.historyWeight restart r t i j := by
  induction t with
  | zero => rw [historyWeight]; unfold addVisit; split <;> simp
  | succ t ih =>
    constructor
    · unfold addVisit; split <;> simp
    · rw [historyWeight]; split
      · exact mul_nonneg (mul_nonneg M.discount_nonneg hr) (add_nonneg ih.1 ih.2)
      · exact le_rfl

/-- `false` accumulates on every visit; `true` replaces the weight on a visit. -/
def geometric (restart : Bool) (hr : 0 ≤ r) : Episode M π J r where
  toRollout := R
  fresh := R.addVisit
  carry := R.historyWeight restart r
  initial := fun _ _ => rfl
  nonneg := R.positive restart hr
  visit := fun t i j h => by simp [addVisit,h]
  fade := by
    intro t i j
    rw [historyWeight]; split
    · exact le_rfl
    · have h := R.positive restart hr t i j
      exact mul_nonneg (mul_nonneg M.discount_nonneg hr) (add_nonneg h.1 h.2)
  predictable := R.known restart
  stopped := by
    rintro (_|t) i j ht <;> simp [addVisit,historyWeight,not_lt.mpr ht]

theorem geometric_update (restart : Bool) (hr : 0 ≤ r) (i : S) (j : J) : (
    let z := fun t => (R.geometric restart hr).z t i j
    z 0 = R.addVisit 0 i j ∧ ∀ t, z (t+1) = if t+1 < R.stop j then
      if R.state (t+1) j = i then (if restart then 1 else 1 + M.discount*r*z t)
      else M.discount*r*z t
    else 0) := by
  refine ⟨add_zero _,fun t => ?_⟩
  by_cases ht : t+1 < R.stop j <;> by_cases hi : R.state (t+1) j = i <;> cases restart <;>
    simp [Episode.z,geometric,historyWeight,addVisit,ht,hi]

/-- A state counts if visited before stopping, including at the first state. -/
def covers : Prop := ∀ i, ∃ j, 0 < R.p j ∧ ∃ t < R.stop j, R.state t j = i

lemma positive_mass (hv : R.covers) (restart : Bool) (hr : 0 ≤ r) (i) :
    0 < (R.geometric restart hr).mass i := by
  obtain ⟨j,hj,t,ht,hs⟩ := hv i
  apply Finset.sum_pos'
  · intro l _; exact mul_nonneg (R.prob.1 _) (Finset.sum_nonneg fun n _ => (R.positive restart hr n i l).1)
  · refine ⟨j,Finset.mem_univ _,mul_pos hj (Finset.sum_pos' (fun n _ => (R.positive restart hr n i j).1)
      ⟨t,Finset.mem_range.mpr (ht.trans_le (R.bounded _)),?_⟩)⟩
    change 0 < R.addVisit t i j
    simp [addVisit,ht,hs]

end Rollout

namespace Episode
variable {Ω : Type*} (Z : Episode M π J r) (C : Uncertainty M)

def run (a : ℕ → ℝ) (x₀ : StateValues S) (X : ℕ → Ω → J) : ℕ → Ω → StateValues S
  | 0, _ => x₀
  | n+1, ω =>
    let x := run a x₀ X n ω
    fun i => x i + a n * Z.increment C x i (X n ω)

/-- The iterate uses one stopped trajectory, not independent samples for each coordinate. -/
theorem run_step (a : ℕ → ℝ) (x₀ : StateValues S) (X : ℕ → Ω → J) (n) (ω) (i) : (
    let x := Z.run C a x₀ X n ω
    let j := X n ω
    Z.run C a x₀ X (n+1) ω i = x i + a n * ∑ t ∈ Finset.range (Z.stop j), Z.z t i j *
      Exploration.tdError C π x (Z.state t j,Z.state (t+1) j)) := by
  simp only [run,Z.stopped_sum,error]

variable [Fintype A] [MeasurableSpace J] [MeasurableSingletonClass J] [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → J} {a : ℕ → ℝ}

theorem limit (hs : RowSampling μ ℱ (fun _ : Unit => Z.p) (fun n ω _ => X n ω))
    (ha : RobbinsMonro a) (x₀ : StateValues S) (hv : ∀ i, 0 < Z.mass i)
    (h : C.Overlap π r L) (hr : 0 ≤ r) (hL : 0 ≤ L) (hk : M.discount*(L+r) < 1)
    {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β) : (
    let k := min (M.discount*(L+r)) (M.discount*(1+β))
    ∃ v, IsFixedPt (M.bellmanPolicy C.proxyOffsets π) v ∧
      ‖v-C.policyValue π‖ ≤ M.discount*β*‖C.policyValue π‖/(1-k) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => Z.run C a x₀ X n ω) atTop (𝓝 v)) := by
  let step := fun n x j i => x i + a n * Z.increment C x i j
  have hq : SampleRun X (Z.run C a x₀ X) step := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨B,hB⟩ := (Set.finite_range (fun ij : S × J => Z.total ij.1 ij.2)).bddAbove
  have hc (i) : Tendsto (fun n => ∑ t ∈ Finset.range n, a t * Z.mass i) atTop atTop := by
    simpa only [Finset.sum_mul] using ha.divergent.atTop_mul_const (hv i)
  obtain ⟨v,hv',_,he,ht⟩ := adaptive_limit C π (fun _ _ => Z) id hq
    (μ := μ) (ℱ := ℱ) ⟨fun n => hs.observed n (),fun n => hs.law n ()⟩ ha (fun _ _ _ _ => rfl)
    (le_max_left 0 B) (fun _ _ i j => (hB ⟨(i,j),rfl⟩).trans (le_max_right ..))
    (Eventually.of_forall fun _ => hc) h hr hL hk hβ hnear
  exact ⟨v,hv',he,ht⟩

end Episode

namespace Rollout
variable [Fintype A] [MeasurableSpace J] [MeasurableSingletonClass J] {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → J} {a : ℕ → ℝ}
  (R : Rollout M π J) (C : Uncertainty M)

/-- Both geometric trace rules converge, with the one-step bias bound. -/
theorem geometric_limit (hs : RowSampling μ ℱ (fun _ : Unit => R.p) (fun n ω _ => X n ω))
    (ha : RobbinsMonro a) (x₀ : StateValues S) (hv : R.covers) (restart : Bool)
    (h : C.Overlap π r L) (hr : 0 ≤ r) (hL : 0 ≤ L) (hk : M.discount*(L+r) < 1)
    {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β) : (
    let k := min (M.discount*(L+r)) (M.discount*(1+β))
    ∃ v, IsFixedPt (M.bellmanPolicy C.proxyOffsets π) v ∧
      ‖v-C.policyValue π‖ ≤ M.discount*β*‖C.policyValue π‖/(1-k) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => (R.geometric restart hr).run C a x₀ X n ω) atTop (𝓝 v)) :=
  (R.geometric restart hr).limit C hs ha x₀ (R.positive_mass hv restart hr) h hr hL hk hβ hnear

/-- No small-discount or short-trace restriction in the nominal case. -/
theorem nominal_limit (hs : RowSampling μ ℱ (fun _ : Unit => R.p) (fun n ω _ => X n ω))
    (ha : RobbinsMonro a) (x₀ : StateValues S) (hv : R.covers) (restart : Bool)
    (hr : 0 ≤ r) (hr' : r ≤ 1) (hz : ∀ i, ∀ u ∈ (C.proxyOffsets i).carrier, u = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => (R.geometric restart hr).run C a x₀ X n ω) atTop (𝓝 (C.policyValue π)) := by
  have hn : C.MismatchBound 0 := by
    intro i u hu
    obtain ⟨w,hw⟩ := (C.trueOffsets i).nonempty
    exact ⟨w,hw,by rw [hz i u hu,hz i w (C.true_subset_proxy i hw)]; simp [rowL1]⟩
  obtain ⟨v,_,he,ht⟩ := R.geometric_limit C hs ha x₀ hv restart (C.nominal_overlap π (fun _ => hz _) hr')
    hr (sub_nonneg.mpr hr') (by simpa using M.discount_lt_one) le_rfl hn
  have he' : v = C.policyValue π := sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by simpa using he) (norm_nonneg _)))
  rwa [he'] at ht

end Rollout
end
end Lemmata.RLModelMismatch
