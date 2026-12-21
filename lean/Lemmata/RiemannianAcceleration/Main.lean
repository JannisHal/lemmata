module

public import Lemmata.RiemannianAcceleration.Statement
public import Lemmata.RiemannianAcceleration.Proof.Lyapunov
public import Lemmata.RiemannianAcceleration.Proof.Boosted
public import Lemmata.RiemannianAcceleration.Proof.Existence
public import Lemmata.RiemannianAcceleration.Proof.Appendix

@[expose] public section

/-! # Accelerated Riemannian optimization with proximal updates -/

namespace Lemmata.RiemannianAcceleration

-- DOCS_BEGIN_MAIN
/-- The potential comparison of Proposition 3. -/
theorem riemacon_lyapunov : RiemaconLyapunov := by
  intro M _ T _ _ _ κmin κmax hU hL hH hκ X f γ D ξ p x q y z hX hdiam hγ hD hξ hf hp hmin hrun k
  exact riemacon_lyapunov_aux hU hL hH hκ hγ hD hξ hX hdiam hf hp hmin hrun k

/-- Theorem 4: the inexact convex rate. -/
theorem riemacon_rate : RiemaconRate := by
  intro M _ T _ _ _ κmin κmax hU hL hH hκ X f γ D ξ p x q y z hX hdiam hγ hD hξ hf hp hmin hrun k hk
  exact ⟨hrun.mem k, riemacon_rate_aux hU hL hH hκ hγ hD hξ hX hdiam hf hp hmin hrun hk⟩

/-- Theorem 4: the strongly convex rate by restarting. -/
theorem riemacon_restart : RiemaconRestart := by
  intro M _ T _ _ _ κmin κmax hU hL hH hκ X f γ D ξ μ p m x q y z hX hdiam hγ hD hξ hμ hf hp
    hmin hm hb hrun j
  exact riemacon_restart_aux hU hL hH hκ hγ hμ hD hξ hX hdiam hf hp hmin hm hb hrun j

/-- Theorem 4 on hyperbolic space, discharging all three comparison hypotheses. -/
theorem riemacon_hyperbolic_rate : RiemaconHyperbolicRate := by
  intro V _ _ s _ X f γ D p x q y z hX hdiam hγ hD hf hp hmin
  dsimp only
  intro hrun k hk
  have h0 : -(1 / s ^ 2) ≤ (0 : ℝ) := neg_nonpos.mpr (by positivity)
  have h := ConstantCurvature.hyperbolic_curvature (V := V) s (-(1 / s ^ 2)) 0 le_rfl h0
  exact ⟨hrun.mem k, riemacon_rate_aux h.1 h.2.1 h.2.2 le_rfl hγ hD le_rfl hX hdiam
    hf hp hmin hrun hk⟩

/-- The radius and accuracy of the outer ball-optimization loop. -/
theorem boosted_riemacon : BoostedRiemacon := by
  intro M _ T _ _ _ κmin κmax hU hL hκ f μ R D ε' p N x q hμ hR hD0 hD hN hε' hf hp hinit
    hb hrun
  refine ⟨boosted_riemacon_aux hU hL hκ hμ hR hD0 hD hf hp hN hε' hb hinit hrun, ?_⟩
  intro L ε hL0 hε hg0 hb2 hsteps
  exact boosted_riemacon_accuracy_aux hU hL hκ hμ hL0 hR hD0 hD hε hf hp hN hε' hb hb2
    hsteps hinit hg0 hrun

/-- A safe explicit small-ball diameter and the curvature dependence of the outer budget. -/
theorem riemacon_ball_diameter {κ R : ℝ} (hκ : κ ≤ 0) (hR : 0 < R) :
    (let D := riemaconBallDiameter κ R
    0 < D ∧ D ≤ 2 * R ∧ 46 * R * -κ * D * Lemmata.Riemannian.zeta κ D ≤ 1 ∧
      R / D ≤ 101 * Lemmata.Riemannian.zeta κ R ^ 2) :=
  riemacon_ball_diameter_aux hκ hR

theorem ball_projection_thm : BallProjection := fun _ _ _ hr hry => ball_projection hr hry

theorem projected_gradient_step : ProjectedGradientStep :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hU hL hκ hX hL0 hζ hxs hD hstep hmin hsm hsc hp =>
    proj_rgd_step hU hL hκ hX hL0 hζ hxs hD hstep hmin hsm hsc hp

theorem printed_projected_rate_fails : PrintedProjectedRateFails := printed_proj_rgd_fails

theorem gradient_descent_sublinear : GradientDescentSublinear :=
  fun _ _ _ _ _ _ _ hL hR hN hstep hsm hcvx hmin hdist =>
    rgd_sublinear hL hR hN hstep hsm hcvx hmin hdist

theorem model_step_rate : ModelStep :=
  fun _ _ _ _ _ _ _ _ hX hL hμ hμL hsm hsc hx hxs hstep =>
    model_step hX hL hμ hμL hsm hsc hx hxs hstep

theorem warm_start_thm : WarmStart :=
  fun _ _ _ _ _ _ _ _ _ _ _ hU hL hκ hX hL' hsm hcvx hx' hstep hp₀ hp =>
    warm_start hU hL hκ hX hL' hsm hcvx hx' hstep hp₀ hp

theorem star_warm_start : StarWarmStart :=
  fun _ _ _ _ _ _ _ _ _ _ _ hU hL hκ hX hL' hsm hcvx hx' hstep hp₀ hp =>
    warm_start_star hU hL hκ hX hL' hsm hcvx hx' hstep hp₀ hp

theorem printed_star_warm_start_fails : PrintedStarWarmStartFails :=
  star_warm_start_printed_fails

theorem subroutine_rate_thm : SubroutineRate :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hU hL hκ hX hL' hμ' hμL hsm hsc hx' hstep hys hp₀ hrun n =>
    subroutine_rate hU hL hκ hX hL' hμ' hμL hsm hsc hx' hstep hys hp₀ hrun n

theorem prox_subroutine_count : ProxSubroutine :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hU hL hκ hX hL0 hc hsm hcvx hXD hx' hstep hys hp₀ hrun hn =>
    prox_subroutine hU hL hκ hX hL0 hc hsm hcvx hXD hx' hstep hys hp₀ hrun hn
-- DOCS_END_MAIN

end Lemmata.RiemannianAcceleration
