module

public import Lemmata.RLModelMismatch.Proof.GTDRegular

@[expose] public section

namespace Lemmata.RLModelMismatch.LinearGTD
open Lemmata.RL MeasureTheory Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {H J Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [Fintype J] [MeasurableSpace J] [MeasurableSingletonClass J] [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {p : J → ℝ}
  {X : ℕ → Ω → J} {a b : ℕ → ℝ}

/-- The corrected linear GTD2 and TDC iterations converge to the unique zero of the
moment loss. There is no projection, assumed boundedness, or contraction test on TD. -/
theorem joint_limit (hp : IsProbabilityRow p)
    (hs : RowSampling μ ℱ (fun _ : Unit => p) (fun n ω _ => X n ω)) (hab : TwoScales a b)
    (s : J → Observation H) (A W : H ≃L[ℝ] H) (hA : system p s A) (hW : gram p s W)
    (tdc : Bool) (θ₀ w₀ : H) : (
    let v := A.symm (rhs p s)
    let q := run s tdc a b θ₀ w₀ X
    (∀ θ, 0 ≤ ⟪moment p s θ,W.symm (moment p s θ)⟫ ∧
      (⟪moment p s θ,W.symm (moment p s θ)⟫ = 0 ↔ θ = v)) ∧
    ∀ᵐ ω ∂μ, Tendsto (fun n => (q n ω).1) atTop (𝓝 v) ∧
      Tendsto (fun n => (q n ω).2 - W.symm (moment p s (q n ω).1)) atTop (𝓝 0) ∧
      Tendsto (fun n => (q n ω).2) atTop (𝓝 0)) := by
  intro v q
  let L := A.trans W.symm
  let x := fun n ω => ((q n ω).1 - v, (q n ω).2 + L ((q n ω).1 - v))
  let g := G s tdc v L
  let r := fun u j => L (g u j)
  let y := Y s v L
  obtain ⟨m,hm,hw⟩ := gram_coercive p s W hp hW
  refine ⟨unique_zero p s A W hA hm hw, ?_⟩
  obtain ⟨k,B,hk,hB,hl⟩ := slow_estimate p s A W hA hW tdc hm hw
  obtain ⟨C,hC,hg⟩ := sample_growth s tdc v L
  have hslow (u : H × H) : ⟪u.1, ∑ j, p j • g u j⟫ + ⟪u.2, ∑ j, p j • r u j⟫ ≤
      -min k m * ‖u.1‖^2 + (B+C) * ‖u.2‖^2 := by
    apply (hl u).trans
    exact add_le_add (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left ..)) (sq_nonneg _))
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC) (sq_nonneg _))
  have hfast (u : H × H) : ⟪u.2, ∑ j, p j • y u j⟫ ≤ -min k m * ‖u.2‖^2 := by
    unfold y v L; rw [fast_mean p s A W hA hW,inner_neg_right,neg_mul]
    exact neg_le_neg ((mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _)).trans (hw _))
  have hr : SampleRun X x (coupledStep g r y a b) := by
    refine ⟨fun _ _ => rfl,fun n ω => ?_⟩
    have he (j) : g (x n ω) j = (s j).slow tdc (q n ω).1 (q n ω).2 := by
      simp only [g,x,G,unpack,add_sub_cancel_right,add_sub_cancel]
    have hf (j) : y (x n ω) j = (s j).fast (q n ω).1 (q n ω).2 := by
      simp only [y,x,Y,unpack,add_sub_cancel_right,add_sub_cancel]
    have hq : q (n+1) ω = ((q n ω).1 + a n • (s (X n ω)).slow tdc (q n ω).1 (q n ω).2,
        (q n ω).2 + b n • (s (X n ω)).fast (q n ω).1 (q n ω).2) := rfl
    simp only [coupledStep,r,he,hf]
    simp only [x,hq,map_add,map_sub,map_smul]
    exact Prod.ext (by dsimp; abel) (by dsimp; abel)
  have hbound (u j) : ‖g u j‖^2 + ‖r u j‖^2 + ‖y u j‖^2 ≤ (B+C) * (1 + pairEnergy u) :=
    (hg u j).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB)
      (add_nonneg zero_le_one (pairEnergy_nonneg _)))
  filter_upwards [coupled_limit hp hs hab g r y (add_nonneg hB hC) (lt_min hk hm) hbound hslow hfast x hr]
    with ω hω
  obtain ⟨hu,he⟩ := hω
  have hL : Tendsto (fun n => L (x n ω).1) atTop (𝓝 0) := by
    simpa only [map_zero,Function.comp_def] using (L.continuous.tendsto 0).comp hu
  refine ⟨?_,he.congr (fun n => ?_),?_⟩
  · simpa only [x,sub_add_cancel,zero_add] using hu.add_const v
  · simp only [x,v,L,ContinuousLinearEquiv.trans_apply,moment_eq p s A hA,map_sub,
      A.apply_symm_apply]; abel
  · simpa only [x, add_sub_cancel_right,sub_zero] using he.sub hL

end
end Lemmata.RLModelMismatch.LinearGTD
