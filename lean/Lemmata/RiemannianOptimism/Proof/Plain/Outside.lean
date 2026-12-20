module

public import Lemmata.RiemannianOptimism.Proof.Plain.Averages

@[expose] public section

namespace Lemmata.RiemannianOptimism.Plain

open Lemmata.Riemannian
open scoped RealInnerProductSpace

noncomputable section Outside

/-- On the analysis region this game is bilinear. The oracle extensions
outside the region are arbitrary; they are never queried in the local run. -/
def exterior : Game (fun _ : ℝ => ℝ) (fun _ : ℝ => ℝ) :=
  ⟨fun x y => x*y - (max 0 (|x|-8))^4*y^2,fun _ y => y,fun x _ => x,1,0⟩

private theorem inside_eq {x : ℝ} (hx : x ∈ Metric.closedBall (0:ℝ) 8) (y : ℝ) :
    exterior.f x y = x*y := by
  simp only [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hx
  simp [exterior,max_eq_left (sub_nonpos.mpr hx)]

private theorem local_data : Region exterior (Metric.closedBall 0 8) (Metric.closedBall 0 8) 0 0 0 1 := by
  have h := euclidean_cosineLower.gConvexSet_closedBall le_rfl (0:ℝ) 8
  have hc : StronglyConvexConcaveOn (Metric.closedBall 0 8) (Metric.closedBall 0 8)
      exterior.f exterior.gx exterior.gy 0 := by
    constructor
    · intro y _ x hx z hz
      dsimp only
      rw [inside_eq hx,inside_eq hz,euclidean_logMap,Real.inner_apply]
      simp only [exterior]
      exact le_of_eq (by ring)
    · intro x hx y _ z _
      dsimp only
      rw [inside_eq hx,inside_eq hx,euclidean_logMap,Real.inner_apply]
      simp only [exterior]
      exact le_of_eq (by ring)
  have hl : SaddleLipschitzOn (Metric.closedBall 0 8) (Metric.closedBall 0 8)
      exterior.gx exterior.gy 1 := by
    refine ⟨fun y _ x _ z _ => ?_,fun x _ y _ z _ => ?_,fun x _ y _ z _ => ?_,fun y _ x _ z _ => ?_⟩ <;>
      simp [exterior,euclidean_transport,dist_eq_norm]
  have hm : Metric.closedBall (0:ℝ) (3*1) ⊆ Metric.closedBall 0 8 :=
    Metric.closedBall_subset_closedBall (by norm_num)
  have hz : (0:ℝ) ∈ Metric.closedBall 0 8 := Metric.mem_closedBall_self (by norm_num)
  exact ⟨⟨h,h,euclidean_curvatureBounds_aux,euclidean_curvatureBounds_aux,le_rfl,zero_lt_one,
    le_rfl,hc,hl⟩,zero_le_one,zero_lt_one,⟨hz,hz,fun x _ => by simp [exterior],
    fun y _ => by norm_num [exterior]⟩,hm,hm⟩

/-- **Theorem 5, local versus global.** From `(0,1)` with `L=R=1` the
first whole-line primal hint objective is unbounded below, despite local
regularity on the printed balls and a global saddle. -/
theorem exterior_failure : (
    let X := Metric.closedBall (0:ℝ) 8
    Region exterior X X 0 0 0 1 ∧
      (∀ x ∈ X, ∀ y : ℝ, exterior.f x y = x*y) ∧
      IsSaddlePointOn Set.univ Set.univ exterior.f 0 0 ∧
      dist (0:ℝ) 0 + dist (1:ℝ) 0 = 1 ∧
      (∀ b : ℝ, ∃ x : ℝ, exterior.f x 1 + dist x 0^2/(2*(1/4)) < b) ∧
      ¬ ∃ p, IsProximalPoint Set.univ (fun x => exterior.f x 1) (1/4) 0 p) := by
  intro X
  have hu (b : ℝ) : ∃ x : ℝ, exterior.f x 1 + dist x 0^2/(2*(1/4)) < b := by
    let t := 100 + |b|
    have ht : 100 ≤ t := le_add_of_nonneg_right (abs_nonneg _)
    have hs : 100*t ≤ t^2 := by nlinarith only [ht]
    have hf : 100*t^2 ≤ t^4 := by
      nlinarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg t),
        mul_le_mul_of_nonneg_right hs (sq_nonneg t)]
    have hb : -b ≤ t-100 := by unfold t; linarith only [neg_le_abs b]
    refine ⟨t+8,?_⟩
    simp only [exterior,Real.dist_eq,sub_zero,abs_of_pos (by linarith : 0 < t+8),add_sub_cancel_right,
      max_eq_right (by linarith : 0 ≤ t)]
    rw [show (2:ℝ)*(1/4) = 2⁻¹ by norm_num,div_inv_eq_mul]
    linarith only [ht,hs,hf,hb]
  refine ⟨local_data,fun _ hx => inside_eq hx,⟨Set.mem_univ _,Set.mem_univ _,
    fun _ _ => by simp [exterior],fun _ _ => by norm_num [exterior]⟩,by norm_num [Real.dist_eq],hu,?_⟩
  rintro ⟨p,hp⟩
  obtain ⟨x,hx⟩ := hu (exterior.f p 1 + dist p 0^2/(2*(1/4)))
  exact hx.not_ge (hp.2 x (Set.mem_univ _))

/-- On that very game the gradient-only trajectory works. Even its weighted
output has a uniform gap on the whole square `[-8,8]²`. -/
theorem exterior_repair (t : ℕ) : (
    let X := Metric.closedBall (0:ℝ) 8
    let z := exterior.run convex 0 1
    let a := geodesicAverage weight (fun i => (z (i+1)).a) t
    let b := geodesicAverage weight (fun i => (z (i+1)).b) t
    a ∈ X ∧ b ∈ X ∧ ∀ u ∈ X, ∀ v ∈ X,
      ((t:ℝ)+1)*(exterior.f a v - exterior.f u b) ≤ 580) := by
  intro X z a b
  have H := (convex_rate local_data (x := 0) (y := 1) (by norm_num [Real.dist_eq]) t).2.2.2.2
  refine ⟨H.1,H.2.1,fun u hu v hv => (H.2.2 u hu v hv).trans ?_⟩
  have du : dist (0:ℝ) u ≤ 8 := (dist_comm _ _).le.trans (Metric.mem_closedBall.mp hu)
  have dv : dist (1:ℝ) v ≤ 9 := by
    have := dist_triangle (1:ℝ) 0 v
    rw [dist_comm 0 v,show dist (1:ℝ) 0 = 1 by norm_num [Real.dist_eq]] at this
    linarith only [this,Metric.mem_closedBall.mp hv]
  change 4*(1:ℝ)*(dist (0:ℝ) u^2+dist (1:ℝ) v^2) ≤ 580
  linarith only [pow_le_pow_left₀ dist_nonneg du 2,pow_le_pow_left₀ dist_nonneg dv 2]

end Outside
end Lemmata.RiemannianOptimism.Plain
