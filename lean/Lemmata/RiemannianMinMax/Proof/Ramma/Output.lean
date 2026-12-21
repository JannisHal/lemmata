module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Uniform
public import Lemmata.RiemannianMinMax.Proof.Ramma.Variants
public import Mathlib.Analysis.Calculus.Gradient.Basic

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian Lemmata.RiemannianGD MeasureTheory Filter Topology
open scoped RealInnerProductSpace

noncomputable section Output

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {D ξ : ℝ}

/-- The first-order condition is exactly the Fréchet gradient of the
exponential pullback at zero when the tangent space is complete. -/
theorem logGradient_iff [HasExpMap M T] {x : M} [CompleteSpace (T x)] {f : M → ℝ} {g : T x} :
    LogGradient f x g ↔ HasGradientAt (fun v => f (expMap x v)) g 0 := by
  rw [LogGradient,tendsto_zero_iff_norm_tendsto_zero,hasGradientAt_iff_tendsto]
  simp only [sub_zero,expMap_zero,norm_div,Real.norm_of_nonneg dist_nonneg]
  simp only [div_eq_inv_mul]
  constructor
  · intro h
    have he : Tendsto (expMap x) (𝓝 0) (𝓝 x) := by
      rw [tendsto_iff_dist_tendsto_zero]
      simp_rw [dist_comm _ x,dist_expMap]
      simpa using continuous_norm.tendsto (0 : T x)
    simpa only [Function.comp_def,dist_expMap,logMap_expMap] using h.comp he
  · intro h
    have hl : Tendsto (logMap x) (𝓝 x) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_logMap]
      simpa using (continuous_const.dist continuous_id : Continuous (fun y => dist x y)).tendsto x
    simpa only [Function.comp_def,norm_logMap,expMap_logMap] using h.comp hl

variable {N : Type*} [MetricSpace N] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]

/-- **Theorem 13 with calibration.** The same partial-gradient assumptions
as for the strong case suffice. The output law concerns the actual gradient
of the pullback of the constrained envelope, not a surrogate norm. -/
theorem calibrated_weak [HasExpMap M T] [HasExpMap N S] [∀ x, CompleteSpace (T x)]
    {A : Domain M D ξ} {B : Domain N D ξ} {F : Game T S} (hD : 0 < D)
    (h : Regular A B (F.calibrate hD)) {ρ : ℝ} (ha : F.a.μ = -ρ) (hr : ρ ≤ F.a.L) (hb : 0 < F.b.μ)
    {γ η Δ ε L : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hx : γ⁻¹ = 3*max F.a.L F.cross) (hy : η⁻¹ = shift ξ F.b.μ F.cross)
    (hu : F.a.L ≤ L) (hv : F.b.L ≤ L) (hl : F.cross ≤ L)
    (hε : 0 < ε) {s : M} {t : N} (hs : s ∈ A.X) (ht : t ∈ B.X)
    (hΔ : ∀ x ∈ A.X, upperValue B.X F.f s - upperValue B.X F.f x ≤ Δ) : (
    let G := F.calibrate hD
    let n := weakRounds γ Δ ε
    let r := weakPath A B G hγ hη ρ ε s t
    let x := fun k => (r k).1
    let P := Measure.uniformOfFinset (Finset.range n)
    let m := moreauEnvelope A.X (upperValue B.X F.f) γ
    let Λ := fixedLog A B G hγ hη
    let H := weakLog A B G hγ hη ρ ε
    0 < n ∧ ((r n).2:ℝ) ≤ (1 + 72*L*Δ/ε^2) * (1392000*ξ^3*Real.sqrt (ξ+L/F.b.μ)*Λ*H^2) ∧
      IsProbabilityMeasure P ∧ 2/3 ≤ P {k | k < n ∧ x k ∈ A.X ∧ ∃ g : T (x k),
        HasGradientAt (fun v => m (expMap (x k) v)) g 0 ∧ ‖g‖ ≤ ε}) := by
  intro G n r x P m Λ H
  have hσ : γ⁻¹ = 3*max G.a.L G.cross := by
    change γ⁻¹ = 3*max (max F.a.L F.cross) F.cross
    rw [max_eq_left (le_max_right ..),hx]
  have hdec := weak_shift F.a.smooth (show 0 ≤ F.cross from h.nonneg) hr hb A.one
  have hν : 0 < γ⁻¹-ρ := by rw [hx]; exact hdec.2.2.1
  have hw : 4*F.cross^2 ≤ (-ρ+γ⁻¹)*(F.b.μ+η⁻¹) := by rw [hx,hy]; exact hdec.2.2.2
  obtain ⟨hn,hcost,_⟩ := weak_rate h ha (hr.trans (le_max_left ..)) hb hγ hη hσ hy
    (max_le hu hl) (max_le hv hl) hl le_rfl le_rfl hε hs ht hΔ
  obtain ⟨_,hP,hgood⟩ := weak_sample h ha hb hγ hη hν hw hε hs ht hΔ
  refine ⟨hn,hcost,hP,hgood.trans (measure_mono ?_)⟩
  rintro k ⟨hk,hmem,g,hg,hg'⟩
  exact ⟨hk,hmem,g,logGradient_iff.mp hg,hg'⟩

end Output
end Lemmata.RiemannianMinMax.Ramma
