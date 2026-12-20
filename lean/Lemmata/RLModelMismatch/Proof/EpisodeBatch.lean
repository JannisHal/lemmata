module

public import Lemmata.RLModelMismatch.Proof.GeometricEpisode

@[expose] public section

namespace Lemmata.RLModelMismatch.Rollout
open Lemmata.RL MeasureTheory Function Filter
open scoped Topology
noncomputable section

variable {S A J Ω : Type*} [Fintype S] [Fintype J] {M : Simulator S A} {π : S → A} {r L : ℝ}
  (R : S → Rollout M π J) (C : Uncertainty M)

/-- Synchronous reading of the update: simulate from each coordinate and use
only that coordinate's trace. The random seed may encode the whole batch. -/
def batch (restart : Bool) (hr : 0 ≤ r) (a : ℕ → ℝ) (x₀ : StateValues S)
    (X : ℕ → Ω → J) : ℕ → Ω → StateValues S
  | 0, _ => x₀
  | n+1, ω =>
    let x := batch restart hr a x₀ X n ω
    fun i => x i + a n * ((R i).geometric restart hr).increment C x i (X n ω)

lemma first_visit (hs : ∀ i j, (R i).state 0 j = i ∧ 0 < (R i).stop j)
    (restart : Bool) (hr : 0 ≤ r) (i : S) : 1 ≤ ((R i).geometric restart hr).mass i := by
  let Z := (R i).geometric restart hr
  have he (j) : 1 ≤ Z.additions i j := by
    have ht := hs i j
    have h₀ : Z.fresh 0 i j = 1 := by simp [Z,geometric,addVisit,ht]
    rw [← h₀]
    exact Finset.single_le_sum (f := fun t => Z.fresh t i j) (fun _ _ => (Z.nonneg ..).1)
      (Finset.mem_range.mpr (ht.2.trans_le (Z.bounded j)))
  calc
    1 = ∑ j, Z.p j := Z.prob.2.symm
    _ ≤ _ := Finset.sum_le_sum fun j _ => le_mul_of_one_le_right (Z.prob.1 _) (he j)

/-- The first visit provides the whole clock requirement. Different starts can
use dependent rollouts under a fixed joint law, encoded in a finite seed. -/
theorem from_starts [Fintype A] [MeasurableSpace J] [MeasurableSingletonClass J]
    [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {X : ℕ → Ω → J} {a : ℕ → ℝ} {p : J → ℝ} (hp : IsProbabilityRow p)
    (hlaw : ∀ i, (R i).p = p) (hs : RowSampling μ ℱ (fun _ : Unit => p) (fun n ω _ => X n ω))
    (hstart : ∀ i j, (R i).state 0 j = i ∧ 0 < (R i).stop j)
    (ha : RobbinsMonro a) (x₀ : StateValues S) (restart : Bool)
    (h : C.Overlap π r L) (hr : 0 ≤ r) (hL : 0 ≤ L) (hk : M.discount*(L+r) < 1)
    {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β) : (
    let k := min (M.discount*(L+r)) (M.discount*(1+β))
    ∃ v, IsFixedPt (M.bellmanPolicy C.proxyOffsets π) v ∧
      ‖v-C.policyValue π‖ ≤ M.discount*β*‖C.policyValue π‖/(1-k) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => batch R C restart hr a x₀ X n ω) atTop (𝓝 v)) := by
  let Z := fun i => (R i).geometric restart hr
  let step := fun n x j i => x i + a n * (Z i).increment C x i j
  have hq : SampleRun X (batch R C restart hr a x₀ X) step := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  obtain ⟨B,hB⟩ := (Set.finite_range (fun t : S × S × J => (Z t.1).total t.2.1 t.2.2)).bddAbove
  have hc (i) : Tendsto (fun n => ∑ t ∈ Finset.range n, a t * (Z i).mass i) atTop atTop := by
    apply tendsto_atTop_mono _ ha.divergent
    exact fun _ => Finset.sum_le_sum fun t _ =>
      le_mul_of_one_le_right (ha.nonneg t) (first_visit R hstart restart hr i)
  obtain ⟨v,hv,_,he,ht⟩ := Episode.adaptive_rows C π (fun _ _ => Z) (fun _ _ => hp)
    (fun _ _ => hlaw) id hq (μ := μ) (ℱ := ℱ) ⟨fun n => hs.observed n (),fun n => hs.law n ()⟩ ha
    (fun _ _ _ _ => rfl) (le_max_left 0 B) (fun _ _ i k j => (hB ⟨(i,k,j),rfl⟩).trans (le_max_right ..))
    (Eventually.of_forall fun _ => hc) h hr hL hk hβ hnear
  exact ⟨v,hv,he,ht⟩

end
end Lemmata.RLModelMismatch.Rollout
