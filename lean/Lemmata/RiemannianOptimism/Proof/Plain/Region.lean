module

public import Lemmata.RiemannianOptimism.Proof.Plain.Round

@[expose] public section

namespace Lemmata.RiemannianOptimism.Plain

open Lemmata.Riemannian

noncomputable section Region

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]

/-- The saddle, the sets and the radius are used for analysis only. -/
structure Region (G : Game T S) (X : Set M) (Y : Set N) (μ : ℝ) (p : M) (q : N) (R : ℝ)
    : Prop extends Regular G X Y μ where
  modulus : μ ≤ G.L
  rad : 0 < R
  saddle : IsSaddlePointOn X Y G.f p q
  ballX : Metric.closedBall p (3*R) ⊆ X
  ballY : Metric.closedBall q (3*R) ⊆ Y

variable {G : Game T S} {X : Set M} {Y : Set N} {p x : M} {q y : N} {μ R : ℝ}

theorem stationary [HasExpMap M T] {κ L r : ℝ} (hU : CosineUpper M κ) (hX : GConvexSet X)
    {f : M → ℝ} {g : ∀ x, T x} (hs : GSmoothOn X f g L) (hp : p ∈ X)
    (hm : ∀ u ∈ X, f p ≤ f u) (hr : 0 < r) (hb : Metric.closedBall p r ⊆ X) : g p = 0 := by
  have hprox : IsProximalPoint X f 1 p p := by
    refine ⟨hp,fun z hz => ?_⟩
    rw [dist_self]; linarith only [hm z hz,sq_nonneg (dist z p)]
  simpa only [logMap_self,smul_zero] using prox_gradient_of_ball_subset hU hX hs zero_lt_one hprox hr hb

omit [MetricSpace M] [MetricSpace N] [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]
    [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] in
theorem Game.nonneg (G : Game T S) (hL : 0 < G.L) (x : M) (y : N) : 0 ≤ G.radius x y := by
  unfold radius; positivity

/-- The squared pilot radius is at most one eighth of the squared distance
of the secondary pair to the saddle, including when both pilots vanish. -/
theorem Region.pilot [HasExpMap M T] [HasExpMap N S] (h : Region G X Y μ p q R) (hx : x ∈ X) (hy : y ∈ Y) :
    8*(G.radius x y)^2 ≤ dist x p^2 + dist y q^2 := by
  have hr := h.rad
  have hL := h.pos
  have h₁ := stationary h.left.1 h.x ((h.lip.1 q h.saddle.2.1).gSmoothOn
    (h.cvx.1 q h.saddle.2.1) h.x) h.saddle.1 h.saddle.2.2.1 (by positivity) h.ballX
  have h₂ := stationary h.right.1 h.y ((lipschitzGrad_neg (h.lip.2.1 p h.saddle.1)).gSmoothOn
    (h.cvx.2 p h.saddle.1) h.y) h.saddle.2.1
    (fun z hz => neg_le_neg (h.saddle.2.2.2 z hz)) (by positivity) h.ballY
  simp only [neg_eq_zero] at h₂
  have ax := norm_grad_le_of_lipschitz (h.lip.1 q h.saddle.2.1) h.saddle.1 hx
  have ay := norm_grad_le_of_lipschitz (h.lip.2.1 p h.saddle.1) h.saddle.2.1 hy
  rw [h₁,norm_zero,add_zero] at ax
  rw [h₂,norm_zero,add_zero] at ay
  have a : max ‖G.gx x y‖ ‖G.gy x y‖ ≤ G.L * (dist x p + dist y q) := by
    apply max_le
    · have ha := (norm_le_norm_sub_add (G.gx x y) (G.gx x q)).trans
        (add_le_add (h.lip.2.2.1 x hx y hy q h.saddle.2.1) ax)
      linarith only [ha]
    · rw [mul_add]
      exact (norm_le_norm_sub_add _ _).trans (add_le_add (h.lip.2.2.2 y hy x hx p h.saddle.1) ay)
  have b : G.radius x y ≤ (dist x p + dist y q)/4 := by
    unfold Game.radius; rw [one_div,inv_mul_le_iff₀ (by positivity)]; linarith only [a]
  nlinarith only [pow_le_pow_left₀ (G.nonneg hL x y) b 2,sq_nonneg (dist x p - dist y q)]

/-- An observable neighborhood contains every inner iterate and is itself
contained in the radius-`3R` region. The comparison is simultaneous over all
comparators; in particular, it does not presume a global proximal witness. -/
theorem Region.round [HasExpMap M T] [HasExpMap N S] [CompleteSpace M] [CompleteSpace N] (h : Region G X Y μ p q R) {c Δ : ℝ} (hc : 1 ≤ c)
    (hΔ : 0 < Δ) (hΔ' : Δ ≤ 1) (hi : Δ⁻¹ ≤ 2*c) (hA : dist x p^2 + dist y q^2 ≤ 2*R^2) : (
    let r := G.radius x y
    let z := G.play c x y
    8*r^2 ≤ dist x p^2 + dist y q^2 ∧ r ≤ R/2 ∧
    3*r+dist x p ≤ 3*R ∧ 3*r+dist y q ≤ 3*R ∧ LocalPaths G x y z.a z.b ∧
    z.a ∈ X ∧ z.b ∈ Y ∧ dist z.x x ≤ 3*r ∧ dist z.y y ≤ 3*r ∧
    ∀ u ∈ X, ∀ v ∈ Y, G.f z.a v - G.f u z.b + G.L/16*r^2 ≤ 2*G.L*(dist x u^2+dist y v^2 +
      (Δ-1-μ/(8*G.L))*(dist z.x u^2+dist z.y v^2))) := by
  intro r z
  have hr := h.rad
  have hx' : dist x p ≤ 3*R/2 := by nlinarith only [hA,hr,sq_nonneg R,sq_nonneg (dist y q)]
  have hy' : dist y q ≤ 3*R/2 := by nlinarith only [hA,hr,sq_nonneg R,sq_nonneg (dist x p)]
  have hx : x ∈ X := h.ballX (Metric.mem_closedBall.mpr (by linarith))
  have hy : y ∈ Y := h.ballY (Metric.mem_closedBall.mpr (by linarith))
  have ha : 8*r^2 ≤ _ := h.pilot hx hy
  have hb : r ≤ R/2 := by nlinarith only [ha,hA,hr]
  have dx : 3*r + dist x p ≤ 3*R := by linarith only [hb,hx']
  have dy : 3*r + dist y q ≤ 3*R := by linarith only [hb,hy']
  obtain ⟨_,paths,qx,px,qy,py,st,dqx,dqy⟩ := play_spec h.toRegular hc hx hy
    ((Metric.closedBall_subset_closedBall' dx).trans h.ballX)
    ((Metric.closedBall_subset_closedBall' dy).trans h.ballY)
  have dh {a : ℝ} (h₀ : 0 ≤ a) (he : a ≤ r) : a^2 ≤ 2*r^2 :=
    (pow_le_pow_left₀ h₀ he 2).trans (by linarith only [sq_nonneg r])
  have hp := paths (budget G.L G.κ r c)
  refine ⟨ha,hb,dx,dy,paths,st.1.2.2.1,st.2.2.2.1,hp.2.2.1,hp.2.2.2,?_⟩
  exact (rioda_unconstrained_credit h.left.1 h.left.2.1 h.left.2.2 h.right.1 h.right.2.1
    h.right.2.2 h.neg le_rfl h.x h.y h.pos h.rad h.nonneg (by linarith only [h.modulus,h.pos])
    h.cvx h.lip h.saddle h.ballX h.ballY hx hy st hc hΔ hΔ' hi hA
    ⟨dh dist_nonneg dqx,dh dist_nonneg dqy⟩).2.2

end Region
end Lemmata.RiemannianOptimism.Plain
