module

public import Lemmata.RiemannianOptimism.Proof.Plain.Run

@[expose] public section

namespace Lemmata.RiemannianOptimism.Plain

open Lemmata.Riemannian

noncomputable section Last

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]

private theorem hint_sq {κ κ' L ε μ : ℝ} (hU : CosineUpper M κ) (hl : CosineLower M κ')
    (hk : κ' ≤ 0) {X : Set M} (hX : GConvexSet X) (hL : 0 < L) (hμ : 0 ≤ μ)
    {f h ℓ : M → ℝ} {g gh : ∀ x, T x} {x p z v a b : M} {d : ℝ} (hp : p ∈ X)
    (hm : ∀ u ∈ X, f p ≤ f u) (hf : StronglyGConvexOn X f g μ) (hc : StronglyGConvexOn X h gh μ)
    (hs : GLipschitzGradOn X gh L) (st : IsRIODStep X ℓ h (1/(4*L)) ε x z v a b)
    (he : 2*(1/(4*L))*ε ≤ 1/16) (hd : ‖gh z - g z‖ ≤ L*d) :
    dist a p^2 ≤ 3/2*(dist x p^2+d^2/4) := by
  have hη : (0:ℝ) < 1/(4*L) := by positivity
  have h₁ := prox_near_minimizer_aux hU hl hk hX hη (hs.gSmoothOn hc hX)
    (hf.gConvexOn hμ) hp hm st.1 hd
  rw [show 2*(1/(4*L))*(L*d) = d/2 by field_simp; ring] at h₁
  have h₂ := played_dist_le hU hl hk hX ((hc.gConvexOn hμ).geodesicallyConvexOn hX) hη st he
  have h₃ : dist a p ≤ dist z p + dist z x/4 := by linarith only [dist_triangle a z p,h₂]
  have h₄ : dist z x^2 + 3/4*dist z p^2 ≤ dist x p^2 + d^2/4 := by
    nlinarith only [h₁,sq_nonneg (d - dist z p)]
  nlinarith only [pow_le_pow_left₀ dist_nonneg h₃ 2,h₄,sq_nonneg (dist z p - 2*dist z x),
    sq_nonneg (dist z x)]

/-- Sharper last-play comparison for *any* admissible round, not just for the
plain-gradient realization. The saddle need only be interior to the local sets. -/
theorem played_gap [HasExpMap M T] [HasExpMap N S] {κ κ' : ℝ} (hU : CosineUpper M κ) (hl : CosineLower M κ')
    (hV : CosineUpper N κ) (hk' : CosineLower N κ') (hk : κ' ≤ 0)
    {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {f : M → N → ℝ} {gx : ∀ x, N → T x} {gy : M → ∀ y, S y} {L μ ε r : ℝ}
    (hL : 0 < L) (hμ : 0 ≤ μ) (hf : StronglyConvexConcaveOn X Y f gx gy μ)
    (hs : SaddleLipschitzOn X Y gx gy L) {p : M} {q : N} (hp : IsSaddlePointOn X Y f p q)
    (hr : 0 < r) (bx : Metric.closedBall p r ⊆ X) (by' : Metric.closedBall q r ⊆ Y)
    {x a x' qx px : M} {y b y' qy py : N} (hx : x ∈ X) (hy : y ∈ Y)
    (st : IsRIODAStep X Y f (1/(4*L)) ε x y qx px qy py a b x' y')
    (he : 2*(1/(4*L))*ε ≤ 1/16) :
    dist a p^2 + dist b q^2 ≤ 15/8*(dist x p^2+dist y q^2) ∧
      f a q - f p b ≤ 15/16*L*(dist x p^2+dist y q^2) := by
  have mx := hp.2.2.1
  have my : ∀ v ∈ Y, -f p q ≤ -f p v := fun v hv => neg_le_neg (hp.2.2.2 v hv)
  have dx := hint_sq hU hl hk hX hL hμ hp.1 mx (hf.1 q hp.2.1) (hf.1 y hy)
    (hs.1 y hy) st.1 he (hs.2.2.1 qx st.1.1.1 y hy q hp.2.1)
  have dy := hint_sq hV hk' hk hY hL hμ hp.2.1 my (hf.2 p hp.1) (hf.2 x hx)
    (lipschitzGrad_neg (hs.2.1 x hx)) st.2 he (d := dist x p) (by
      rw [neg_sub_neg,norm_sub_rev]; exact hs.2.2.2 qy st.2.1.1 x hx p hp.1)
  have d : dist a p^2 + dist b q^2 ≤ 15/8*(dist x p^2+dist y q^2) := by linarith only [dx,dy]
  have sx := (hs.1 q hp.2.1).gSmoothOn (hf.1 q hp.2.1) hX
  have sy := (lipschitzGrad_neg (hs.2.1 p hp.1)).gSmoothOn (hf.2 p hp.1) hY
  have ax := sx.le_of_grad_eq_zero hp.1 (stationary hU hX sx hp.1 mx hr bx) st.1.2.2.1
  have ay := sy.le_of_grad_eq_zero hp.2.1 (stationary hV hY sy hp.2.1 my hr by') st.2.2.2.1
  rw [dist_comm p a] at ax
  rw [dist_comm q b] at ay
  exact ⟨d,by linarith only [ax,ay,mul_le_mul_of_nonneg_left d hL.le]⟩

theorem shift_rate {L μ A D g : ℝ} (hμ : 0 < μ) (hu : μ ≤ L) (hA : 0 ≤ A) {i : ℕ}
    (hd : D ≤ ((ratio L μ)⁻¹)^i*A) (hg : g ≤ 15/16*L*D) :
    g ≤ ((ratio L μ)⁻¹)^(i+1)*(L*A) := by
  have hL := hμ.trans_le hu
  have hr : 0 < ratio L μ := by unfold ratio; positivity
  have h : 15/16 ≤ (ratio L μ)⁻¹ := by
    rw [← one_div,le_div_iff₀ hr]; unfold ratio; field_simp; linarith only [hu,hL]
  have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ L*((ratio L μ)⁻¹)^i*A by positivity)
  rw [pow_succ]
  linarith only [hg,hh,mul_le_mul_of_nonneg_left hd hL.le]

/-- **Theorem 5, all positive accuracies.** `i+1` is the number of complete
rounds. The radius in the logarithm can be replaced by the true initial energy,
and the factor two inside the logarithm is unnecessary. -/
theorem strong_horizon [HasExpMap M T] [HasExpMap N S] {κ κ' : ℝ} (hm : CurvatureBounds M κ κ') (hn : CurvatureBounds N κ κ')
    (hk : κ ≤ 0) (hk' : κ' ≤ 0) {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {f : M → N → ℝ} {gx : ∀ x, N → T x} {gy : M → ∀ y, S y} {μ L R : ℝ} {ρ : ℕ → ℝ}
    (hμ : 0 < μ) (hu : μ ≤ L) (hr : 0 < R) (hf : StronglyConvexConcaveOn X Y f gx gy μ)
    (hs : SaddleLipschitzOn X Y gx gy L) {p : M} {q : N} (hp : IsSaddlePointOn X Y f p q)
    (bx : Metric.closedBall p (3*R) ⊆ X) (by' : Metric.closedBall q (3*R) ⊆ Y)
    {x qx px a : ℕ → M} {y qy py b : ℕ → N}
    (run : IsRIODARun X Y f (1/(4*L)) (fun t => riodaPrecisionUnconstrained L κ (ρ t) (8*L/μ))
      x y qx px qy py a b)
    (hρ : ∀ t, dist (x t) p^2+dist (y t) q^2 ≤ 2*R^2 →
      dist (qx t) (x t)^2 ≤ 2*ρ t^2 ∧ dist (qy t) (y t)^2 ≤ 2*ρ t^2)
    (h₀ : dist (x 0) p^2+dist (y 0) q^2 ≤ R^2) (i : ℕ) : (
    let A := dist (x 0) p^2+dist (y 0) q^2
    f (a i) q - f p (b i) ≤ ((1+μ/(16*L))⁻¹)^(i+1)*(L*A) ∧
      ∀ ε > 0, 17*L*Real.log (L*A/ε) ≤ ((i:ℝ)+1)*μ → f (a i) q - f p (b i) ≤ ε) := by
  intro A
  have hL := hμ.trans_le hu
  have ha : 0 ≤ A := by unfold A; positivity
  have hd := (rioda_unconstrained_stronglyConvex_aux hm.1 hm.2.1 hm.2.2 hn.1 hn.2.1 hn.2.2 hk hk' hX hY
    hμ hu hr hf hs hp bx by' run hρ h₀).1 i
  have h := (played_gap hm.1 hm.2.1 hn.1 hn.2.1 hk' hX hY hL hμ.le hf hs hp (by positivity) bx by'
    (run.mem i).1 (run.mem i).2.1 (run.2.2 i) (two_mul_riodaPrecisionUnconstrained_le hL hk
      ((le_div_iff₀ hμ).mpr (by linarith)))).2
  have g := shift_rate hμ hu ha hd h
  exact ⟨g,fun ε he hlog => g.trans (rate_pow_le_of_log hμ hu (mul_nonneg hL.le ha) he (i+1)
    (by push_cast; exact hlog))⟩

end Last
end Lemmata.RiemannianOptimism.Plain
