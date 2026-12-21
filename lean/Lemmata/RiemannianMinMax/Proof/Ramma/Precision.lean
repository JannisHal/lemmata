module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Reduction

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian
open scoped RealInnerProductSpace

noncomputable section Precision

private theorem segment (r : ℝ) : GConvexSet (Set.Icc (0:ℝ) r) := by
  intro x hx z hz t ht
  have h := (convex_Icc (𝕜 := ℝ) (0:ℝ) r) hx hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  change x + t * (z - x) ∈ Set.Icc (0:ℝ) r
  convert h using 1
  simp only [smul_eq_mul]; ring

private theorem quadratic (r a : ℝ) : (
    let X := Set.Icc (0:ℝ) r
    let g := fun x : ℝ => (x^2-a^2)/2
    StronglyGConvexOn X g (fun x => x) 1 ∧ GSmoothOn X g (fun x => x) 1 ∧
      ∀ x ∈ X, ∀ z ∈ X, |g x - g z| ≤ r*dist x z) := by
  intro X g
  have he (x z : ℝ) : g x + ⟪x,logMap x z⟫ + 1/2*dist x z^2 = g z := by
    change g x + ⟪x,z-x⟫ + 1/2*dist x z^2 = g z
    rw [Real.dist_eq,sq_abs,Real.inner_apply]; unfold g; ring
  refine ⟨fun x _ z _ => (he x z).le,fun x _ z _ => (he x z).ge,fun x hx z hz => ?_⟩
  rw [show g x - g z = (x+z)/2*(x-z) by unfold g; ring,abs_mul,Real.dist_eq]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith only [hx.1,hx.2,hz.1],by linarith only [hx.2,hz.2]⟩

/-- The printed outer tolerances of Lemma 29 do not suffice. The game has
unit moduli, zero coupling, slice Lipschitz bound `C = r`, and a zero gradient
at the saddle. The candidate even solves its response exactly. -/
theorem outer_counterexample {r : ℝ} (hr : 0 < r) (hu : r ≤ 1/8) : (
    let X := Set.Icc (0:ℝ) r
    let f := fun x y : ℝ => (x^2-y^2)/2
    let ε := r^2/4
    let ε₁ := ε/(4*r)
    let ε₂ := ε/(8*r)
    IsCompact X ∧ GConvexSet X ∧ IsSaddlePointOn X X f 0 0 ∧
    (∀ y ∈ X, StronglyGConvexOn X (fun x => f x y) (fun x => x) 1 ∧
      GSmoothOn X (fun x => f x y) (fun x => x) 1 ∧
      ∀ x ∈ X, ∀ z ∈ X, |f x y - f z y| ≤ r*dist x z) ∧
    (∀ x ∈ X, StronglyGConvexOn X (fun y => -f x y) (fun y => y) 1 ∧
      GSmoothOn X (fun y => -f x y) (fun y => y) 1 ∧
      ∀ y ∈ X, ∀ z ∈ X, |f x y - f x z| ≤ r*dist y z) ∧
    r ∈ X ∧ IsMaxResponse X f r 0 ∧
    (∀ x ∈ X, upperValue X f r - upperValue X f x ≤ ε₁) ∧ upperValue X f r - f r 0 ≤ ε₂ ∧
    dualityGap X X f r 0 = 2*ε ∧ ¬ IsApproxSaddlePointOn X X f ε r 0) := by
  intro X f ε ε₁ ε₂
  have hz : (0:ℝ) ∈ X := ⟨le_rfl,hr.le⟩
  have high (x : ℝ) : IsMaxResponse X f x 0 := ⟨hz,fun y _ => by unfold f; nlinarith [sq_nonneg y]⟩
  have low : IsMinResponse X f 0 0 := ⟨hz,fun x _ => by unfold f; nlinarith [sq_nonneg x]⟩
  refine ⟨isCompact_Icc,segment r,⟨hz,hz,low.2,(high 0).2⟩,fun y _ => quadratic r y,
    fun x _ => ?_,⟨hr.le,le_rfl⟩,high r,fun x _ => ?_,?_,?_,?_⟩
  · have he : (fun y => -f x y) = fun y => (y^2-x^2)/2 := by funext y; unfold f; ring
    rw [he]
    exact ⟨(quadratic r x).1,(quadratic r x).2.1,fun y hy z hz' => by
      rw [show f x y - f x z = -((y^2-x^2)/2 - (z^2-x^2)/2) by unfold f; ring,abs_neg]
      exact (quadratic r x).2.2 y hy z hz'⟩
  · rw [(high r).upperValue_eq,(high x).upperValue_eq]
    have hb : ε₁ = r/16 := by unfold ε₁ ε; field_simp; ring
    rw [hb]; unfold f; nlinarith only [mul_le_mul_of_nonneg_right hu hr.le,sq_nonneg x]
  · rw [(high r).upperValue_eq,sub_self]; unfold ε₂ ε; positivity
  · rw [dualityGap,(high r).upperValue_eq,low.lowerValue_eq]; unfold f ε; ring
  · intro h
    have H := h.2.2 0 hz 0 hz
    unfold f ε at H; nlinarith only [H,sq_pos_of_pos hr]

/-- Even with zero coupling, the squared upper bound obtained by substituting
Lemma 30's two tolerances is twice the square of its claimed target. Here
`P = ε₁² (μₓ γ)³ / (Cₖ² ξ)` and `b` is the shifted primal modulus. -/
theorem middle_test {P C b ν : ℝ} (hP : 0 < P) (hC : 0 < C) (hb : 0 < b) (hν : 0 < ν) : (
    let ε₃ := ν*P/64
    let ε₄ := b*P/128
    let B := Real.sqrt 2*C*Real.sqrt (4*ε₄/b + 2*ε₃/ν)
    let t := C*Real.sqrt P/4
    B^2 = 2*t^2 ∧ t < B) := by
  intro ε₃ ε₄ B t
  have he : B^2 = 2*t^2 := by
    unfold B t ε₃ ε₄
    rw [mul_pow,mul_pow,div_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt hP.le,
      Real.sq_sqrt (by positivity)]
    field_simp; ring
  have ht : 0 < t := by unfold t; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  exact ⟨he,by nlinarith only [he,ht,hB]⟩

end Precision
end Lemmata.RiemannianMinMax.Ramma
