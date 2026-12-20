module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Reduction

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian
open scoped RealInnerProductSpace NNReal

noncomputable section Calibration

/-- Use a smoothness bound that covers the cross constant. The pre-existing
ambient bound is discarded, not used as an assumption. -/
def Scale.calibrate (a : Scale) (c : ℝ) {D : ℝ} (hD : 0 < D) : Scale :=
  let hu := a.smooth.trans_le (le_max_left a.L c)
  ⟨a.μ,max a.L c,2*D*max a.L c,hu,by positivity⟩

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {D ξ : ℝ}

def Game.calibrate (F : Game T S) (hD : 0 < D) : Game T S :=
  { F with a := F.a.calibrate F.cross hD, b := F.b.calibrate F.cross hD }

private theorem continuous_slice {A : Domain M D ξ} {f : M → ℝ} {g : ∀ x, T x} {G L : ℝ}
    (hg : 0 < G) (hl : 0 < L) (hs : GSmoothOn A.X f g L) (hb : ∀ x ∈ A.X, ‖g x‖ ≤ G) :
    ContinuousOn f A.X := by
  have hD := A.nonneg
  let K : ℝ≥0 := ⟨G + L/2*D, by positivity⟩
  have h (x z : M) (hx : x ∈ A.X) (hz : z ∈ A.X) : f z - f x ≤ K * dist x z := by
    have hi := real_inner_le_norm (g x) (logMap x z)
    rw [norm_logMap] at hi
    change f z - f x ≤ (G + L/2*D)*dist x z
    linarith only [hs x hx z hz,hi,mul_le_mul_of_nonneg_right (hb x hx) (dist_nonneg (x := x) (y := z)),
      mul_le_mul_of_nonneg_right (A.diam x hx z hz) (by positivity : 0 ≤ L*dist x z)]
  suffices LipschitzOnWith K f A.X from this.continuousOn
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx z hz
  rw [Real.dist_eq,abs_le]
  exact ⟨by linarith only [h x z hx hz],by rw [dist_comm]; exact h z x hz hx⟩

/-- **Corollary 22.** A feasible gradient zero supplies the ambient bound
for a single smooth slice. Neither the zero nor an ambient bound on the
objective's Lipschitz constant is needed as input to the solver. -/
theorem zero_rate [HasExpMap M T] {A : Domain M D ξ} {a : Scale} {f : M → ℝ} {g : ∀ x, T x}
    (ha : 0 < a.μ) (hG : a.G = D*a.L) (hf : StronglyGConvexOn A.X f g a.μ)
    (hg : GLipschitzGradOn A.X g a.L) {p : M} (hp : p ∈ A.X) (hz : g p = 0)
    {u : M} (hu : u ∈ A.X) {ε : ℝ} (hε : 0 < ε) : (
    let r := response A a g u ε
    let H := max 1 (responseLog A a ε)
    r.1 ∈ A.X ∧ (∀ y ∈ A.X, f r.1 - f y ≤ ε) ∧ r.2 = responseCost A a ε ∧
      (r.2:ℝ) ≤ 96*ξ*Real.sqrt (ξ*max a.ratio (9*ξ))*H^2) := by
  intro r H
  have hb (x : M) (hx : x ∈ A.X) : ‖g x‖ ≤ a.G := by
    have hl := hg x hx p hp
    rw [hz,map_zero,sub_zero] at hl
    rw [hG,mul_comm]
    exact hl.trans (mul_le_mul_of_nonneg_left (A.diam _ hx _ hp) a.smooth.le)
  have hs := hg.gSmoothOn hf A.cvx
  have h : Slice A a f g := ⟨continuous_slice (A := A) a.bound a.smooth hs hb,hf,hs,hb⟩
  obtain ⟨hx,hgap,hcost⟩ := response_spec h ha hu hε
  refine ⟨hx,hgap,hcost,?_⟩
  have hZ := trial_penalty (A := A) (a := a) (by linarith only [hG,a.bound])
  have hc := response_bound ha hZ (le_max_left 1 (responseLog A a ε)) (le_max_right ..)
  rw [condition,(riemaconSCCondition_cap (inv_pos.mpr a.smooth) A.one ha).2,
    show riemaconSCCondition a.L⁻¹ a.μ = a.ratio by
      have := a.smooth; unfold riemaconSCCondition Scale.ratio; field_simp] at hc
  change ((response A a g u ε).2:ℝ) ≤ _
  rw [hcost]
  norm_num at hc
  exact hc

/-- The paper's separate gradient Lipschitz assumptions and a common feasible
zero supply every slice hypothesis for the new scales, even when the cross
constant is much larger than either within-slice constant. -/
theorem calibrate_spec {A : Domain M D ξ} {B : Domain N D ξ} {F : Game T S} (hD : 0 < D)
    (hx : ∀ y ∈ B.X, StronglyGConvexOn A.X (fun x => F.f x y) (fun x => F.gx x y) F.a.μ)
    (hy : ∀ x ∈ A.X, StronglyGConvexOn B.X (fun y => -F.f x y) (fun y => F.gy y x) F.b.μ)
    (hu : ∀ y ∈ B.X, GLipschitzGradOn A.X (fun x => F.gx x y) F.a.L)
    (hv : ∀ x ∈ A.X, GLipschitzGradOn B.X (fun y => F.gy y x) F.b.L)
    (hc : 0 ≤ F.cross)
    (hxy : ∀ x ∈ A.X, ∀ y ∈ B.X, ∀ z ∈ B.X, ‖F.gx x y - F.gx x z‖ ≤ F.cross*dist y z)
    (hyx : ∀ y ∈ B.X, ∀ x ∈ A.X, ∀ z ∈ A.X, ‖F.gy y x - F.gy y z‖ ≤ F.cross*dist x z)
    {p : M} {q : N} (hp : p ∈ A.X) (hq : q ∈ B.X) (h₁ : F.gx p q = 0) (h₂ : F.gy q p = 0) :
    Regular A B (F.calibrate hD) := by
  refine ⟨fun y h => ?_,fun x h => ?_,hxy,hyx,hc⟩
  · have hs := ((hu y h).gSmoothOn (hx y h) A.cvx).of_le (le_max_left F.a.L F.cross)
    have hb (x : M) (ha : x ∈ A.X) := gradient_bound F.a.smooth.le hc hu hxy hp hq h₁ ha h
    exact ⟨continuous_slice (A := A) (F.calibrate hD).a.bound (F.calibrate hD).a.smooth hs hb,hx y h,hs,hb⟩
  · have hs := ((hv x h).gSmoothOn (hy x h) B.cvx).of_le (le_max_left F.b.L F.cross)
    have hb (y : N) (ha : y ∈ B.X) := gradient_bound F.b.smooth.le hc hv hyx hq hp h₂ ha h
    exact ⟨continuous_slice (A := B) (F.calibrate hD).b.bound (F.calibrate hD).b.smooth hs hb,hy x h,hs,hb⟩

end Calibration
end Lemmata.RiemannianMinMax.Ramma
