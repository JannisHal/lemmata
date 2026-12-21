module

public import Lemmata.RiemannianOptimism.Statement
public import Lemmata.RiemannianOptimism.Proof.RiodaExact
public import Lemmata.RiemannianOptimism.Proof.Stopping
public import Lemmata.RiemannianOptimism.Proof.ProjectedProx
public import Lemmata.RiemannianOptimism.Proof.DomainExamples
public import Lemmata.RiemannianOptimism.Proof.Plain.Outside
public import Lemmata.RiemannianOptimism.Proof.Plain.Escape
public import Lemmata.RiemannianOptimism.Proof.Plain.Monitor
public import Lemmata.RiemannianOptimism.Proof.Compact

@[expose] public section

/-!
# Riemannian implicit optimism: the results

The original statements in `Statement.lean` retain their interfaces. The stronger
one-step and regret inequalities, domain examples and plain-gradient results are
stated directly in the imported modules.
-/

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian

-- DOCS_BEGIN_MAIN
theorem prox_optimality_gradient : ProxOptimalityGradient :=
  fun _ hU _ _ _ _ _ _ _ _ hX hs hη hq hy => inner_le_of_isProximalPoint hU hX hs hη hq hy

theorem prox_accuracy : ProxAccuracy :=
  fun _ _ hU hL hκ _ _ _ _ _ _ _ hX hf hη hp ha hval =>
    sq_dist_le_of_isProximalPoint hU hL hκ hX hf hη hp ha hval

theorem riod_step_exact : RIODStepExact :=
  fun _ _ hU hL hκ _ _ _ _ _ _ _ _ _ _ _ _ hX hη hμ hℓ hh ha hb hu =>
    ⟨riod_step_exact_aux hU hL hκ hX hη hμ hℓ hh ha hb hu,
      riod_step_exact_norm hU hL hκ hX hη hμ hℓ hh ha hb hu⟩

theorem riod_exact_regret : RIODExactRegret :=
  fun _ _ hU hL hκ _ _ _ _ _ _ _ _ _ _ _ hX hη hμ hℓ hh hrun hu N =>
    riod_exact_regret_aux hU hL hκ hX hη hμ hℓ hh hrun hu N

theorem riod_exact_dynamic : RIODExactDynamic :=
  fun _ _ hU hL hκ _ _ _ _ _ _ _ _ _ _ _ _ hX hD hη hμ hℓ hh hrun hu N =>
    riod_exact_dynamic_aux hU hL hκ hX hD hη hμ hℓ hh hrun hu N

theorem riod_step : RIODStep :=
  fun _ _ hU hL hH hκmin hκ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hX hη hμ hμη hℓ hh hlip hstep hε
      hε4 hΔ hΔ1 hE hu =>
    ⟨riod_step_aux hU hL hH hκmin hκ hX hη hμ hμη hℓ hh hlip hstep hε hε4 hΔ hΔ1 hE hu,
      fun hC => riod_step_norm_aux hU hL hH hκmin hκ hX hη hμ hμη hℓ hh hlip hstep hε hε4 hΔ
        hΔ1 hE hu hC⟩

theorem riod_precision : RIODPrecision := fun _ L κ D G _ t hη hκ hD hγ0 hγ =>
  ⟨riodPrecision_nonneg hη t, two_mul_riodPrecision_lt hη L κ D G t,
    riodConstant_add_le hη hκ hD hγ0 hγ t⟩

theorem riod_dynamic_regret : RIODDynamicRegret :=
  fun _ _ hU hL hH hκmin hκ _ _ _ _ _ _ _ _ G _ _ _ _ _ _ hX hD0 hD hη hμ hμη hℓ hh hlip hrun
      hG hu N =>
    riod_regret_aux (G := fun _ => G) hU hL hH hκmin hκ hX hD0 hD hη hμ hμη hℓ hh hlip hrun hG
      hu N

theorem riod_regret : RIODRegret :=
  fun _ _ hU hL hH hκmin hκ _ _ _ _ _ _ _ G _ _ _ _ _ u hX hD0 hD hη hℓ hh hlip hrun hG hu
      N => by
    have h := riod_regret_aux (G := fun _ => G) hU hL hH hκmin hκ hX hD0 hD hη le_rfl (by simp)
      (fun t => gConvexOn_iff.mp (hℓ t)) hh hlip hrun hG (u := fun _ => u) (fun _ => hu) N
    simp only [zero_div, zero_mul, add_zero, dist_self, Finset.sum_const_zero, mul_zero,
      zero_add] at h
    exact h

theorem online_to_minmax : OnlineToMinMax := by
  intro M _ T _ _ _ N _ S _ _ _ κmin κmax hUM hLM hHM hUN hLN hHN hκmin hκ X Y f gx gy μ L η ε
    Δ Ex Ey x y qx px qy py a b x' y' u v hX hY hη hμ hμη hL0 hf hlip hx hy hstep hε hε4 hΔ hΔ1
    hEx hEy hu hv
  exact reduction_aux hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hη hμ hμη hL0 hf hlip hx hy hstep
    hε hε4 hΔ hΔ1 hEx hEy hu hv

theorem rioda_step : RIODAStep := by
  intro M _ T _ _ _ N _ S _ _ _ κmin κmax hUM hLM hHM hUN hLN hHN hκmin hκ X Y f gx gy μ L η ε
    Δ Ex Ey x y qx px qy py a b x' y' u v hX hY hη hμ hμη hL0 hηL hf hlip hx hy hstep hε hε4 hΔ
    hΔ1 hEx hEy hu hv hCx hCy
  exact rioda_step_aux hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hη hμ hμη hL0 hηL hf hlip hx hy
    hstep hε hε4 hΔ hΔ1 hEx hEy hu hv hCx hCy

theorem rioda_precision : RIODAPrecision := fun _ _ _ _ _ _ hL hκ hE hΔ hΔ1 hγ0 hγ =>
  ⟨riodaPrecision_nonneg hL hκ hE hΔ hΔ1, two_mul_riodaPrecision_lt hL hκ hE hΔ hΔ1,
    riodaConstant_le hL hκ hE hΔ hΔ1 hγ0 hγ⟩

theorem rioda_convex : RIODAConvex := by
  intro M _ T _ _ _ N _ S _ _ _ κmin κmax hUM hLM hHM hUN hLN hHN hκmin hκ X Y f gx gy L G ε₀
    xs ys x y qx px qy py a b hX hY hL hε₀ hf hlip hs hrun hGx hGy
  have h := rioda_convex_aux (G := fun _ => G) hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hL hε₀ hf
    hlip hs hrun hGx hGy
  refine ⟨h.1, h.2, fun t ht => ?_⟩
  have h1 := h.2 t
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  by_contra hcon
  rw [not_le] at hcon
  nlinarith [mul_lt_mul_of_pos_left hcon (by positivity : (0 : ℝ) < (t : ℝ) + 1)]

theorem rioda_duality_gap : RIODADualityGap := by
  intro M _ T _ _ _ N _ S _ _ _ κmin κmax hUM hLM hHM hUN hLN hHN hκmin hκ X Y DX DY f gx gy L
    G ε₀ x y qx px qy py a b hX hY hDX hDY hL hε₀ hf hlip hrun hGx hGy t
  exact rioda_duality_gap_aux (G := fun _ => G) hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hDX hDY
    hL hε₀ hf hlip hrun hGx hGy t

theorem rioda_stronglyConvex : RIODAStronglyConvex := by
  intro M _ T _ _ _ N _ S _ _ _ κmin κmax hUM hLM hHM hUN hLN hHN hκmin hκ X Y f gx gy μ L G
    ε₀ xs ys x y qx px qy py a b hX hY hμ hμL hε₀ hf hlip hs hrun hGx hGy
  exact rioda_stronglyConvex_aux (G := fun _ => G) hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hμ
    hμL hε₀ hf hlip hs hrun hGx hGy

theorem rioda_exact_step : RIODAExactStep := by
  intro M _ T _ _ _ N _ S _ _ _ κmin κmax hUM hLM hUN hLN hκ X Y f gx gy μ L η x y a b x' y' u
    v hX hY hη hμ hL0 hηL hf hlip hx hy ha hb hx' hy' hu hv
  exact rioda_exact_step_aux hUM hLM hUN hLN hκ hX hY hη hμ hL0 hηL hf hlip hx hy ha hb hx'
    hy' hu hv

theorem rioda_exact_convex : RIODAExactConvex := by
  intro M _ T _ _ _ N _ S _ _ _ κmin κmax hUM hLM hUN hLN hκ X Y f gx gy L η x y a b u v hX hY
    hη hL0 hηL hf hlip hrun hu hv t
  exact rioda_exact_convex_aux hUM hLM hUN hLN hκ hX hY hη hL0 hηL hf hlip hrun hu hv t

theorem rioda_exact_saddle : RIODAExactSaddle := by
  intro M _ T _ _ _ N _ S _ _ _ κmin κmax hUM hLM hUN hLN hκ X Y f gx gy μ L η xs ys x y a b
    hX hY hη hμ hL0 hηL hf hlip hs hrun
  exact rioda_exact_saddle_aux hUM hLM hUN hLN hκ hX hY hη hμ hL0 hηL hf hlip hs hrun

theorem rioda_hyperbolic_space : RIODAHyperbolicSpace := by
  intro V _ _ W _ _ s s' _ _ κ hs hs' X Y f gx gy L G ε₀ xs ys x y qx px qy py a b hX hY hL
    hε₀ hf hlip hsad hrun hGx hGy
  have h0 : -(1 / s ^ 2) ≤ (0 : ℝ) := by
    have : (0 : ℝ) ≤ 1 / s ^ 2 := by positivity
    linarith
  have h0' : -(1 / s' ^ 2) ≤ (0 : ℝ) := by
    have : (0 : ℝ) ≤ 1 / s' ^ 2 := by positivity
    linarith
  have hM := ConstantCurvature.hyperbolic_curvature (V := V) s κ 0 hs h0
  have hN := ConstantCurvature.hyperbolic_curvature (V := W) s' κ 0 hs' h0'
  have h := rioda_convex κ 0 hM.1 hM.2.1 hM.2.2 hN.1 hN.2.1 hN.2.2 (hs.trans h0) le_rfl X Y f
    gx gy L G ε₀ xs ys x y qx px qy py a b hX hY hL hε₀ hf hlip hsad hrun hGx hGy
  exact h.2

theorem prox_near_minimizer : ProxNearMinimizer := by
  intro M _ T _ _ _ κmin κmax hU hL hκ X h hs gh gs Lh η δ x q xs hX hη hh hc hxs hmin hq hδ
  have h1 := prox_near_minimizer_aux hU hL hκ hX hη hh hc hxs hmin hq hδ
  have hδ0 : 0 ≤ δ := (norm_nonneg _).trans hδ
  exact ⟨h1, sq_add_sq_le_real dist_nonneg (by positivity) (by linarith)⟩

theorem prox_gradient_interior : ProxGradientInterior := by
  intro M _ T _ _ _ _ κ hU X h gh Lh η r x q hX hh hη hq hr hball
  exact prox_gradient_of_ball_subset hU hX hh hη hq hr hball

theorem rioda_distances : RIODADistances := by
  intro M _ T _ _ _ N _ S _ _ _ κmin κmax hUM hLM hUN hLN hκ X Y f gx gy μ L η ε xs ys x y qx px
    qy py a b x' y' hX hY hη hμ hL0 hηL hf hlip hs hx hy hstep hε16
  exact rioda_distances_aux hUM hLM hUN hLN hκ hX hY hη hμ hL0 hηL hf hlip hs hx hy hstep hε16

theorem rioda_unconstrained_precision : RIODAUnconstrainedPrecision :=
  fun _ _ R _ _ _ _ _ hL hκ hc hΔc he hd hG0 hG =>
    ⟨riodaPrecisionUnconstrained_nonneg hL hκ hc,
      two_mul_riodaPrecisionUnconstrained_le hL hκ hc,
      unconstrained_constant_le (R := R) hL hκ hc hΔc he hd hG0 hG⟩

theorem rioda_unconstrained_step : RIODAUnconstrainedStep := by
  intro M _ T _ _ _ _ N _ S _ _ _ _ κmin κmax hUM hLM hHM hUN hLN hHN hκmin hκ X Y f gx gy μ L R
    c Δ xs ys x y qx px qy py a b x' y' hX hY hL hR hμ hμL hf hlip hs hBX hBY hx hy hstep hc hΔ
    hΔ1 hΔc hA
  exact rioda_unconstrained_round hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hL hR hμ hμL hf hlip
    hs hBX hBY hx hy hstep hc hΔ hΔ1 hΔc hA
    (unconstrained_dq_le hUM hLM hUN hLN hκmin hκ hX hY hL hμ hf hlip hs hx hy hstep hc hA)

theorem rioda_unconstrained_convex : RIODAUnconstrainedConvex := by
  intro M _ T _ _ _ _ N _ S _ _ _ _ κmin κmax hUM hLM hHM hUN hLN hHN hκmin hκ X Y f gx gy L R
    xs ys x y qx px qy py a b hX hY hL hR hf hlip hs hBX hBY hrun h0
  have h := rioda_unconstrained_convex_aux (ρ := fun _ => R) hUM hLM hHM hUN hLN hHN hκmin hκ hX
    hY hL hR hf hlip hs hBX hBY hrun
    (fun t hA => unconstrained_dq_le hUM hLM hUN hLN hκmin hκ hX hY hL le_rfl hf hlip hs
      (hrun.mem t).1 (hrun.mem t).2.1 (hrun.2.2 t)
      (by nlinarith [Nat.cast_nonneg (α := ℝ) t]) hA) h0
  refine ⟨h.1, h.2.1, h.2.2, fun ε₀ t ht => ?_⟩
  have h1 := h.2.2 t
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  by_contra hcon
  rw [not_le] at hcon
  nlinarith [mul_lt_mul_of_pos_left hcon (by positivity : (0 : ℝ) < (t : ℝ) + 1)]

theorem rioda_unconstrained_stronglyConvex : RIODAUnconstrainedStronglyConvex := by
  intro M _ T _ _ _ _ N _ S _ _ _ _ κmin κmax hUM hLM hHM hUN hLN hHN hκmin hκ X Y f gx gy μ L R
    xs ys x y qx px qy py a b hX hY hμ hμL hR hf hlip hs hBX hBY hrun h0
  have hL : 0 < L := lt_of_lt_of_le hμ hμL
  exact rioda_unconstrained_stronglyConvex_aux (ρ := fun _ => R) hUM hLM hHM hUN hLN hHN hκmin
    hκ hX hY hμ hμL hR hf hlip hs hBX hBY hrun
    (fun t hA => unconstrained_dq_le hUM hLM hUN hLN hκmin hκ hX hY hL hμ.le hf hlip hs
      (hrun.mem t).1 (hrun.mem t).2.1 (hrun.2.2 t)
      (by rw [le_div_iff₀ hμ]; linarith) hA) h0

theorem rioda_unconstrained_hyperbolic_space : RIODAUnconstrainedHyperbolicSpace := by
  intro V _ _ W _ _ s s' _ _ κ hs hs' X Y f gx gy L R xs ys x y qx px qy py a b hX hY hL hR hf
    hlip hsad hBX hBY hrun h0
  have h0s : -(1 / s ^ 2) ≤ (0 : ℝ) := by
    have : (0 : ℝ) ≤ 1 / s ^ 2 := by positivity
    linarith
  have h0s' : -(1 / s' ^ 2) ≤ (0 : ℝ) := by
    have : (0 : ℝ) ≤ 1 / s' ^ 2 := by positivity
    linarith
  have hM := ConstantCurvature.hyperbolic_curvature (V := V) s κ 0 hs h0s
  have hN := ConstantCurvature.hyperbolic_curvature (V := W) s' κ 0 hs' h0s'
  have h := rioda_unconstrained_convex κ 0 hM.1 hM.2.1 hM.2.2 hN.1 hN.2.1 hN.2.2
    (hs.trans h0s) le_rfl X Y f gx gy L R xs ys x y qx px qy py a b hX hY hL hR hf hlip hsad
    hBX hBY hrun h0
  exact ⟨h.2.1, h.2.2.1⟩

theorem composite_warm_start : CompositeWarmStart := by
  intro M _ T _ _ _ X f g gf L x x' z hc hs hx hstep hz
  exact composite_warm_start_aux hc hs hx hstep hz

theorem composite_nonexpansive : CompositeNonexpansive := by
  intro M _ T _ _ _ X f g gf L μ xs x x' hX hc hs hF hxs hmin hx hstep
  exact composite_nonexpansive_aux hX hc hs hF hxs hmin hx hstep

theorem composite_prox_rate : CompositeProxRate := by
  intro M _ T _ _ _ κ hLow hκ X h gh L η x q y hX hη hL hc hs hx hq hrun s
  exact composite_prox_rate_aux hLow hκ hX hη hc hs hL hx hq hrun s

theorem prox_gradient_criterion : ProxGradientCriterion := by
  intro M _ T _ _ _ κmin κmax hU hLow hκ X h gh η ε x q a hX hη hε hc hq ha hg
  exact prox_gradient_criterion_aux hU hLow hκ hX hη hε hc hq ha hg

theorem riod_implement : RIODImplement := by
  intro M _ T _ _ _ κ hLow hκ X ℓ h g gh L η ε x q p y y' τ τ' hX hL hη hℓc hℓs hhc hhs hx hq
    hp hy hy' hε hτ hτ'
  exact riod_implement_aux hLow hκ hX hL hη hℓc hℓs hhc hhs hx hq hp hy hy' hε hτ hτ'

theorem rioda_implement : RIODAImplement := by
  intro M _ T _ _ _ N _ S _ _ _ κ hLM hLN hκ X Y f gx gy μ L ε x y qx px qy py ya yx yb yy τ hX
    hY hL hμ hf hlip hx hy hround hτ
  exact rioda_step_composite_aux hLM hLN hκ hX hY hL hμ hf hlip hx hy hround hτ

theorem rioda_precision_steps : RIODAPrecisionSteps :=
  ⟨fun _ _ _ _ _ _ hL hκ hE hΔ hΔ1 hτ => rioda_precision_steps_aux hL hκ hE hΔ hΔ1 hτ,
    fun _ _ _ _ _ hL hκ hc hτ => rioda_unconstrained_precision_steps_aux hL hκ hc hτ⟩

theorem rioda_composite_iterates : RIODACompositeIterates := by
  intro M _ T _ _ _ N _ S _ _ _ κmin κmax hUM hLM hUN hLN hκ X Y f gx gy μ L R xs ys x y qx px
    qy py ya yx yb yy τ hX hY hL hμ hR hf hlip hs hx hy hround hA s
  exact rioda_composite_iterates_aux hUM hLM hUN hLN hκ hX hY hL hμ hR hf hlip hs hx hy hround
    hA s

theorem riod_composite : RIODComposite := by
  intro M _ T _ _ _ κmin κmax hU hLow hH hκmin hκ X D ℓ h g gh L η x q p y y' τ u hX hD0 hD hL hη
    hℓ hℓs hh hlip hx0 hq hp hy hy' hnext hτ hu n
  exact riod_composite_aux hU hLow hH hκmin hκ hX hD0 hD hL hη hℓ hℓs hh hlip hx0 hq hp hy hy'
    hnext hτ hu n

theorem rioda_composite : RIODAComposite := by
  intro M _ T _ _ _ N _ S _ _ _ κmin κmax hUM hLM hHM hUN hLN hHN hκmin hκ X Y f gx gy L ε₀ xs
    ys x y qx px qy py ya yx yb yy τ hX hY hL hε₀ hf hlip hs hx0 hy0 hround hnext hτ t
  exact rioda_composite_aux hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hL hε₀ hf hlip hs hx0 hy0
    hround hnext hτ t

theorem rioda_unconstrained_composite : RIODAUnconstrainedComposite := by
  intro M _ T _ _ _ _ N _ S _ _ _ _ κmin κmax hUM hLM hHM hUN hLN hHN hκmin hκ X Y f gx gy L R
    xs ys x y qx px qy py ya yx yb yy τ hX hY hL hR hf hlip hs hBX hBY hx0 hy0 hround hnext hτ
    h0
  exact rioda_unconstrained_composite_aux hUM hLM hHM hUN hLN hHN hκmin hκ hX hY hL hR hf hlip
    hs hBX hBY hx0 hy0 hround hnext hτ h0

theorem rioda_composite_stronglyConvex : RIODACompositeStronglyConvex :=
  rioda_composite_stronglyConvex_aux

theorem rioda_unconstrained_composite_stronglyConvex : RIODAUnconstrainedCompositeStronglyConvex :=
  rioda_unconstrained_composite_stronglyConvex_aux

theorem riod_composite_stopping : RIODCompositeStopping :=
  riod_composite_stopping_aux

theorem rioda_composite_stopping : RIODACompositeStopping :=
  rioda_composite_stopping_aux

theorem gradient_gap : GradientGap := by
  intro M _ T _ _ _ f grad L xs xb xp hL hs hlip hg hmin hstep
  exact gradient_gap_aux hL hs hlip hg hmin hstep

theorem saddle_exists_thm : SaddleExists :=
  fun _ _ _ _ _ _ _ _ hX hY hXc hYc hx₀ hy₀ hμ hf hlx huy =>
    saddle_exists hX hY hXc hYc hx₀ hy₀ hμ hf hlx huy
-- DOCS_END_MAIN

end Lemmata.RiemannianOptimism
