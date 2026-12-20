module

public import Lemmata.RLModelMismatch.Proof.Episode

@[expose] public section

namespace Lemmata.RLModelMismatch.Episode
open Lemmata.RL MeasureTheory Function Filter
open scoped Topology
noncomputable section

variable {S A J : Type*} [Fintype S] [Fintype J] {M : Simulator S A} {π : S → A} {r L : ℝ}
  (Z : Episode M π J r) (C : Uncertainty M)

/-- The expected cancellation is followed by a pathwise estimate. Carried mass is
subtracted with coefficient one, not with the contraction factor. -/
theorem paired_bound (h : C.Overlap π r L) (x y : StateValues S) (i : S) (j : J) :
    |(∑ t ∈ Finset.range Z.cap, Z.paired C x t i j) - ∑ t ∈ Finset.range Z.cap, Z.paired C y t i j| ≤
      (Z.additions i j - (1-M.discount*(L+r))*Z.total i j)*‖x-y‖ := by
  let k := M.discount*(L+r)
  have he : ∑ t ∈ Finset.range Z.cap, (k*Z.z t i j - Z.carry (t+1) i j) =
      Z.additions i j - (1-k)*Z.total i j := by
    have ht := Finset.sum_range_sub (fun t => Z.carry t i j) Z.cap
    rw [Finset.sum_sub_distrib,(Z.stopped _ i j (Z.bounded j)).2,Z.initial] at ht
    simp only [Finset.sum_sub_distrib,← Finset.mul_sum,total,z,Finset.sum_add_distrib,additions]
    linarith only [ht]
  rw [← he,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro t _
  have hf : 0 ≤ M.discount*r*Z.z t i j - Z.carry (t+1) i j := sub_nonneg.mpr (Z.fade ..)
  have hx : |x (Z.state (t+1) j)-y (Z.state (t+1) j)| ≤ ‖x-y‖ := norm_le_pi_norm (x-y) _
  rw [paired,paired,add_sub_add_comm,← mul_sub,← mul_sub]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_mul,abs_of_nonneg (Z.z_nonneg ..),abs_of_nonneg hf]
  unfold k
  linarith only [mul_le_mul_of_nonneg_left (C.remainder_lip π h x y (Z.state t j)) (Z.z_nonneg t i j),
    mul_le_mul_of_nonneg_left hx hf]

/-- A contraction estimate with no division by the expected fresh mass. This
includes the case of zero mass and uses the same law at both inputs. -/
theorem contraction (h : C.Overlap π r L) (hk : M.discount*(L+r) < 1)
    (x y : StateValues S) (i : S) :
    |Z.mass i * (x-y) i + (rowDot Z.p (Z.increment C x i) - rowDot Z.p (Z.increment C y i))| ≤
      Z.mass i * (M.discount*(L+r)*‖x-y‖) := by
  rw [Pi.sub_apply,mul_sub,← add_sub_add_comm,Z.cancellation,Z.cancellation,← rowDot_sub_right]
  unfold mass rowDot
  rw [Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro j _
  rw [Pi.sub_apply,abs_mul,abs_of_nonneg (Z.prob.1 _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Z.prob.1 _)
  apply (Z.paired_bound C h x y i j).trans
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left (Z.additions_le i j) (sub_nonneg.mpr hk.le)]

lemma growth (h : C.Overlap π r L) (hr : 0 ≤ r) (hL : 0 ≤ L) {B : ℝ}
    (hb : ∀ i j, Z.total i j ≤ B) (x : StateValues S) (i : S) (j : J) :
    |Z.increment C x i j| ≤ B * (‖M.bellmanPolicy C.proxyOffsets π 0‖ + M.discount*(L+r+2)+1) * (1+‖x‖) := by
  let T := M.bellmanPolicy C.proxyOffsets π
  let A := ‖T 0‖ + M.discount*(L+r+2)+1
  have hd := M.discount_nonneg
  have ha : 0 ≤ A := by unfold A; positivity
  have hl := C.overlap_lip π h hr hL x 0
  rw [sub_zero x] at hl
  have ht : ‖T x‖ ≤ ‖T 0‖ + M.discount*(L+r) * ‖x‖ := by
    unfold T; linarith only [hl,norm_sub_norm_le (M.bellmanPolicy C.proxyOffsets π x)
      (M.bellmanPolicy C.proxyOffsets π 0)]
  have he (t) : |Z.error C x t j| ≤ A * (1+‖x‖) := by
    let s := Z.state t j
    let p := M.nominal (s,π s)
    have heq : Z.error C x t j = T x s + M.discount * (x (Z.state (t+1) j)-rowDot p x) - x s := by
      simp only [error,Exploration.tdError,T,Simulator.bellmanPolicy,Simulator.bellmanRows_apply,s,p]; ring
    have hp := abs_rowDot_le p x
    rw [rowL1_eq_one (M.nominal_prob (s,π s)),one_mul] at hp
    have hr' : |x (Z.state (t+1) j)-rowDot p x| ≤ ‖x‖ + ‖x‖ :=
      (abs_sub ..).trans (add_le_add (norm_le_pi_norm x _) hp)
    rw [heq]
    apply (abs_sub ..).trans
    apply (add_le_add (abs_add_le ..) (norm_le_pi_norm x s)).trans
    rw [abs_mul,abs_of_nonneg hd]
    have hb' : |T x s| ≤ ‖T 0‖ + M.discount*(L+r)*‖x‖ := (norm_le_pi_norm (T x) s).trans ht
    unfold A
    linarith only [hb',mul_le_mul_of_nonneg_left hr' hd,mul_nonneg (norm_nonneg (T 0)) (norm_nonneg x),
      mul_nonneg hd (show 0 ≤ L+r+2 by positivity)]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ t ∈ Finset.range Z.cap, Z.z t i j * (A*(1+‖x‖)) := Finset.sum_le_sum fun t _ => by
      rw [abs_mul,abs_of_nonneg (Z.z_nonneg ..)]
      exact mul_le_mul_of_nonneg_left (he t) (Z.z_nonneg ..)
    _ ≤ _ := by
      rw [← Finset.sum_mul,mul_assoc B]; exact mul_le_mul_of_nonneg_right (hb _ _) (by positivity)

variable {Ω D : Type*} [MeasurableSpace J] [MeasurableSingletonClass J] [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → J}
  {a : ℕ → ℝ} {q : ℕ → Ω → D} {step : ℕ → D → J → D}

/-- Coordinate-specific episodes driven by one finite random seed. Its conditional
law can encode a joint law of paths and change with the entire pre-episode state. -/
theorem adaptive_rows [Fintype A] (π : S → A) (plan : ℕ → D → S → Episode M π J r)
    {p : ℕ → D → J → ℝ} (hp : ∀ n x, IsProbabilityRow (p n x))
    (hlaw : ∀ n x i, (plan n x i).p = p n x)
    (u : D → StateValues S) (hq : SampleRun X q step) (hs : SampleRun.AdaptiveLaw μ ℱ p q X)
    (ha : RobbinsMonro a) (he : ∀ n x i j, u (step n x j) i = u x i + a n * (plan n x i).increment C (u x) i j)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n x i k j, (plan n x i).total k j ≤ B)
    (hv : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, a t * (plan t (q t ω) i).mass i) atTop atTop)
    (h : C.Overlap π r L) (hr : 0 ≤ r) (hL : 0 ≤ L) (hk : M.discount*(L+r) < 1)
    {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β) : (
    let T := M.bellmanPolicy C.proxyOffsets π
    let k := min (M.discount*(L+r)) (M.discount*(1+β))
    ∃ v, IsFixedPt T v ∧ (∀ w, IsFixedPt T w → w = v) ∧
      ‖v-C.policyValue π‖ ≤ M.discount*β*‖C.policyValue π‖/(1-k) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => u (q n ω)) atTop (𝓝 v)) := by
  obtain ⟨v,hv',hu,hbias⟩ := C.overlap_solution π h hr hL hk hβ hnear
  have hd := M.discount_nonneg
  refine ⟨v,hv',hu,hbias,hq.adaptive_limit hs hp u v
    (fun n x i => (plan n x i).increment C (u x) i) (fun n x i => (plan n x i).mass i) ha (by positivity) hk
    (L := B * (‖M.bellmanPolicy C.proxyOffsets π 0‖ + M.discount*(L+r+2)+1)) (by positivity)
    (fun n x i => (plan n x i).mass_bounds (hb n x i) i)
    (fun n x i => (plan n x i).growth C h hr hL (hb n x i) (u x) i) ?_ he hv⟩
  intro n x i
  have ht := (plan n x i).contraction C h hk (u x) v i
  rwa [(plan n x i).fixed C hv',sub_zero,hlaw] at ht

/-- The episode plan and its sampling law can be chosen from the entire pre-episode
state. All coordinates use the same path and the table is frozen throughout it. -/
theorem adaptive_limit [Fintype A] (π : S → A) (plan : ℕ → D → Episode M π J r)
    (u : D → StateValues S) (hq : SampleRun X q step)
    (hs : SampleRun.AdaptiveLaw μ ℱ (fun n x => (plan n x).p) q X)
    (ha : RobbinsMonro a) (he : ∀ n x i j, u (step n x j) i = u x i + a n * (plan n x).increment C (u x) i j)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ n x i j, (plan n x).total i j ≤ B)
    (hv : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, a t * (plan t (q t ω)).mass i) atTop atTop)
    (h : C.Overlap π r L) (hr : 0 ≤ r) (hL : 0 ≤ L) (hk : M.discount*(L+r) < 1)
    {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β) : (
    let T := M.bellmanPolicy C.proxyOffsets π
    let k := min (M.discount*(L+r)) (M.discount*(1+β))
    ∃ v, IsFixedPt T v ∧ (∀ w, IsFixedPt T w → w = v) ∧
      ‖v-C.policyValue π‖ ≤ M.discount*β*‖C.policyValue π‖/(1-k) ∧
      ∀ᵐ ω ∂μ, Tendsto (fun n => u (q n ω)) atTop (𝓝 v)) := by
  exact adaptive_rows C π (fun n x _ => plan n x) (fun n x => (plan n x).prob)
    (fun _ _ _ => rfl) u hq hs ha he hB (fun n x _ => hb n x) hv h hr hL hk hβ hnear

end
end Lemmata.RLModelMismatch.Episode
