module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Logs

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian

noncomputable section Reduction

/-- Separate numerical tests of the two tolerances and the final distance
budget in the parameter table. Take unit target, curvature factor and gap
coefficient, and `γ μ = 1/16` at the level being tested. The last comparison
is against Algorithm 4's tolerance, not the printed reciprocal power. -/
theorem table_test : (
    let t := Real.sqrt ((1/16:ℝ)^3)
    let δ := (1/16:ℝ)/32
    let τ := tolerance (1/16) 1 1 1
    τ = 1/512 ∧ t/4 = 1/256 ∧ 1/(8*t) = 8 ∧ Real.sqrt (2*δ) = 1/16 ∧
      τ < t/4 ∧ τ < 1/(8*t) ∧ τ < Real.sqrt (2*δ)) := by
  have ht : Real.sqrt ((1/16:ℝ)^3) = 1/64 := by
    rw [show (1/16:ℝ)^3 = (1/64:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hd : Real.sqrt (2*((1/16:ℝ)/32)) = 1/16 := by
    rw [show 2*((1/16:ℝ)/32) = (1/16:ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hr : Real.sqrt 16 = 4 := by rw [show (16:ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have he : tolerance (1/16) 1 1 1 = 1/512 := by
    norm_num [tolerance,factor,condition,riemaconSCModulus,riemaconSCCondition,
      riemaconSCGrowth,riemaconSCTolerance,min_def,hr]
  dsimp only
  rw [ht,hd,he]; norm_num

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {D ξ : ℝ}
  {A : Domain M D ξ} {B : Domain N D ξ} {F : Game T S}

/-- A common zero of the two partial gradients suffices to supply the ambient
bound. This is a separate hypothesis, not a consequence of constrained optimality. -/
theorem gradient_bound {A : Domain M D ξ} {B : Domain N D ξ} {g : ∀ x, N → T x} {u c : ℝ}
    (hu : 0 ≤ u) (hc : 0 ≤ c)
    (h₁ : ∀ y ∈ B.X, GLipschitzGradOn A.X (fun x => g x y) u)
    (h₂ : ∀ x ∈ A.X, ∀ y ∈ B.X, ∀ z ∈ B.X, ‖g x y - g x z‖ ≤ c*dist y z)
    {p : M} {q : N} (hp : p ∈ A.X) (hq : q ∈ B.X) (hz : g p q = 0)
    {x : M} {y : N} (hx : x ∈ A.X) (hy : y ∈ B.X) : ‖g x y‖ ≤ 2*D*max u c := by
  have h := h₁ q hq x hx p hp
  simp only [hz,map_zero,sub_zero] at h
  have h₃ := (h₂ x hx y hy q hq).trans (mul_le_mul_of_nonneg_left (B.diam _ hy _ hq) hc)
  have h₄ := h.trans (mul_le_mul_of_nonneg_left (A.diam _ hx _ hp) hu)
  linarith only [norm_le_norm_sub_add (g x y) (g x q),h₃,h₄,
    mul_le_mul_of_nonneg_right (le_max_left u c) A.nonneg,
    mul_le_mul_of_nonneg_right (le_max_right u c) A.nonneg]

/-- Two-sided regularization and half the target accuracy. Exact cost for
convex–concave or one-sided strongly convex–concave games, with the same shifts
as in the strongly convex–concave bound, applied to the regularized scales. -/
theorem regularized_run [HasExpMap M T] [HasExpMap N S] {A : Domain M D ξ} {B : Domain N D ξ}
    {F : Game T S} (h : Regular A B F)
    (ha : 0 ≤ F.a.μ) (hb : 0 ≤ F.b.μ) (hD : 0 < D)
    {r γ η ε : ℝ} (hr : 0 < r) (hγ : 0 < γ) (hη : 0 < η) (hε : 0 < ε) (he : r⁻¹ = ε/(2*D^2))
    (hx : γ⁻¹ = shift ξ (F.a.μ+r⁻¹) F.cross) (hy : η⁻¹ = shift ξ (F.b.μ+r⁻¹) F.cross)
    {s : M} {t : N} (hs : s ∈ A.X) (ht : t ∈ B.X) : (
    let G := ((F.prox A hr s).swap.prox B hr t).swap
    let z := ramma A B G hγ hη (ε/2) s t
    IsApproxSaddlePointOn A.X B.X F.f ε z.1.1 z.1.2 ∧ z.2 = total A B G hγ hη (ε/2)) := by
  intro G z
  have hg : Regular A B G := ((h.prox hr (A.near hs)).swap.prox hr (B.near ht)).swap
  have h₁ : 0 < G.a.μ := add_pos_of_nonneg_of_pos ha (inv_pos.mpr hr)
  have h₂ : 0 < G.b.μ := add_pos_of_nonneg_of_pos hb (inv_pos.mpr hr)
  have hw : 4*G.cross^2 ≤ (G.a.μ+γ⁻¹)*(G.b.μ+η⁻¹) := by
    rw [hx,hy]
    exact (ramma_corrected_shift (zero_le_one.trans A.one) h₁ h₂ h.nonneg).2.2.1
  have hz := ramma_spec hg h₁ h₂ hγ hη hw (half_pos hε) hs ht
  refine ⟨?_,hz.2⟩
  have hf : G.f = regularizedPayoff F.f (ε/(2*D^2)) (ε/(2*D^2)) s t := by
    rw [show G.f = nestedProxPayoff F.f r r s t from inner_payoff F A B hr hr s t,← he]
    funext x y; unfold nestedProxPayoff primalProxPayoff regularizedPayoff; ring
  have hh : IsApproxSaddlePointOn A.X B.X G.f (ε/2) z.1.1 z.1.2 := hz.1
  rw [hf] at hh
  exact regularization_accuracy hD hε.le (fun _ hx' => A.diam _ hx' _ hs) (fun _ hy' => B.diam _ hy' _ ht) hh

end Reduction
end Lemmata.RiemannianMinMax.Ramma
