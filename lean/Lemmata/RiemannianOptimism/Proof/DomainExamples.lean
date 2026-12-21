module

public import Lemmata.RiemannianOptimism.Proof.Composite

@[expose] public section

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian Lemmata.RiemannianGD

noncomputable section Tests

/-- The two printed precisions do not give the asserted inequalities on
`C`. Their corrected versions are tested on precisely the same inputs. -/
theorem precision_tests : (
    let η : ℝ := 1/4
    let Δ : ℝ := 1/4
    let E : ℝ := (1/100)/6
    let C := fun ε e G => riodConstant η 1 0 (2*η*ε) Δ e G
    let a := min (1/8) ((Δ⁻¹*(40+E))⁻¹)
    let b := min (1/8) ((Δ⁻¹*32)⁻¹)
    3 < C a E 1 ∧ C (riodaPrecision 1 0 1 E Δ) E 1 ≤ 1/4 ∧
      2*η*b = 1/256 ∧ C b (1/2) 4 = 179/504 ∧ 1/4 < C b (1/2) 4 ∧
      C (riodaPrecisionUnconstrained 1 0 1 8) (1/2) 4 ≤ 1/8) := by
  norm_num [riodConstant,riodaPrecision,riodaPrecisionUnconstrained,min_def]

/-- A continuous real-valued regularizer, quadratic on the analysis ball,
then linearly decreasing to a positive plateau. -/
def shelf (y : ℝ) := min (y^2/2) (max (1/100) (121/200-119/20*(|y|-11/10)))

private theorem shelf_eq {y : ℝ} (hy : y ∈ Metric.closedBall (0:ℝ) (11/10)) : shelf y = y^2/2 := by
  simp only [Metric.mem_closedBall,Real.dist_eq,sub_zero] at hy
  have h := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at h
  exact min_eq_left (le_max_of_le_right (by linarith only [hy,h]))

private theorem model_min (y : ℝ) :
    3/100 ≤ (1-y)^2/2+shelf y ∧ ((1-y)^2/2+shelf y ≤ 3/100 → y = 6/5) := by
  by_cases h : shelf y = y^2/2
  · rw [h]
    have he : 3/100 < (1-y)^2/2+y^2/2 := by nlinarith only [sq_nonneg (y-1/2)]
    exact ⟨he.le,fun h' => False.elim (he.not_ge h')⟩
  have he : shelf y = max (1/100) (121/200-119/20*(|y|-11/10)) :=
    (min_choice _ _).resolve_left h
  rw [he]
  rcases le_or_gt (6/5:ℝ) |y| with ha|ha
  · have hb : (1:ℝ)/100 ≤ max (1/100) (121/200-119/20*(|y|-11/10)) := le_max_left ..
    rcases le_or_gt (6/5:ℝ) y with hy|hy
    · constructor
      · nlinarith only [hy,hb]
      · intro hh; nlinarith only [hy,hb,hh,sq_nonneg (y-6/5)]
    · have hneg : y ≤ -(6/5) := by rcases le_abs.mp ha with h'|h' <;> linarith
      constructor
      · nlinarith only [hneg,hb,sq_nonneg y]
      · intro hh; exfalso; nlinarith only [hneg,hb,sq_nonneg y,hh]
  · have hb := le_max_right (1/100:ℝ) (121/200-119/20*(|y|-11/10))
    have he' : (3:ℝ)/100 < (1-y)^2/2 + max (1/100) (121/200-119/20*(|y|-11/10)) := by
      nlinarith only [sq_nonneg (|y|-6/5),sq_abs y,le_abs_self y,ha,hb]
    exact ⟨he'.le,fun hh => False.elim (he'.not_ge hh)⟩

/-- **Corollary 24, whole-space counterexample and local repair.** Both
models have minimizers, but only the local one obeys the distance bound.
The whole-space minimizing step is unique. -/
theorem composite_escape : (
    let X := Metric.closedBall (0:ℝ) (11/10)
    let f := fun _ : ℝ => (0:ℝ)
    let g := fun _ : ℝ => (0:ℝ)
    GConvexSet X ∧ (1:ℝ) ∈ X ∧ GConvexOn X f g ∧ GSmoothOn X f g 1 ∧
    Continuous shelf ∧ (∀ y : ℝ, 0 ≤ shelf y ∧ (shelf y = 0 ↔ y = 0)) ∧
    (∀ y ∈ X, shelf y = y^2/2) ∧ StronglyGeodesicallyConvexOn X shelf 1 ∧
    GeodesicallyConvexOn X shelf ∧
    IsCompositeStep Set.univ g shelf 1 1 (6/5) ∧
    (∀ z, IsCompositeStep Set.univ g shelf 1 1 z → z = 6/5) ∧
    dist (1:ℝ) 0^2 < dist (6/5:ℝ) 0^2 ∧
    IsCompositeStep X g shelf 1 1 (1/2) ∧ dist (1/2:ℝ) 0^2 ≤ dist (1:ℝ) 0^2) := by
  intro X f g
  have hX : GConvexSet X := euclidean_cosineLower.gConvexSet_closedBall le_rfl _ _
  have hc : StronglyGConvexOn X shelf (fun y => y) 1 := by
    intro x hx y hy
    rw [shelf_eq hx,shelf_eq hy,Real.dist_eq,sq_abs,euclidean_logMap,Real.inner_apply]
    exact le_of_eq (by ring)
  have hs : shelf (6/5) = 1/100 := by norm_num [shelf]
  refine ⟨hX,by norm_num [X,Metric.mem_closedBall,Real.dist_eq],?_,?_,by unfold shelf; fun_prop,
    ?_,fun _ hy => shelf_eq hy,hc.stronglyGeodesicallyConvexOn hX,
    (hc.gConvexOn zero_le_one).geodesicallyConvexOn hX,⟨Set.mem_univ _,?_⟩,?_,
    by norm_num [Real.dist_eq],⟨by norm_num [X,Metric.mem_closedBall,Real.dist_eq],?_⟩,
    by norm_num [Real.dist_eq]⟩
  · intro x _ y _; simp [f,g]
  · intro x _ y _; simp [f,g]
  · intro y
    have hb : 0 < max (1/100:ℝ) (121/200-119/20*(|y|-11/10)) := lt_max_of_lt_left (by norm_num)
    refine ⟨le_min (by positivity) hb.le,?_,fun h => by rw [h]; norm_num [shelf]⟩
    intro h
    by_contra hn
    exact (lt_min (by positivity : 0 < y^2/2) hb).ne h.symm
  · intro y _
    simp only [g,inner_zero_left,zero_add,Real.dist_eq,sq_abs,hs]
    linarith only [(model_min y).1]
  · intro z hz
    have h := hz.2 (6/5) (Set.mem_univ _)
    simp only [g,inner_zero_left,zero_add,Real.dist_eq,sq_abs,hs] at h
    exact (model_min z).2 (by linarith only [h])
  · intro y hy
    have hh : shelf (1/2) = 1/8 := by norm_num [shelf]
    simp only [g,inner_zero_left,zero_add,Real.dist_eq,sq_abs,hh,shelf_eq hy]
    nlinarith only [sq_nonneg (y-1/2)]

end Tests
end Lemmata.RiemannianOptimism
