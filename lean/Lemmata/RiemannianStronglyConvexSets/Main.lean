module

public import Lemmata.RiemannianStronglyConvexSets.Statement
public import Lemmata.RiemannianStronglyConvexSets.Proof.Sphere
public import Lemmata.RiemannianStronglyConvexSets.Proof.Axis
public import Lemmata.RiemannianStronglyConvexSets.Proof.Hyperbolic
public import Lemmata.RiemannianStronglyConvexSets.Proof.Existence

@[expose] public section

/-!
# Strong convexity of sets in Riemannian manifolds: the results

Each theorem proves the proposition of the same name in `Statement.lean`.
-/

namespace Lemmata.RiemannianStronglyConvexSets

open Lemmata.Riemannian Lemmata.ConstantCurvature

-- DOCS_BEGIN_MAIN
theorem strong_convexity_scaling : StrongConvexityScaling := fun _ _ =>
  ⟨fun hα hK => hK.scaling hα, fun _ hα hconv hclosed => euclid_equiv hα hconv hclosed⟩

theorem riemannian_scaling : RiemannianScaling := fun _ _ hα hC => hC.scaling hα

theorem riemannian_geodesic : RiemannianGeodesic := fun _ _ _ _ _ hα hl hL hd hC =>
  hC.geodesicStronglyConvex hα hd hl hL

theorem geodesic_double : GeodesicDouble := fun _ _ _ _ _ hd =>
  ⟨fun hl hC => hC.geodesicStronglyConvex hd hl, fun hL hC => hC.double hd hL⟩

theorem cap_needs_expMap : CapNeedsExpMap := fun _ _ _ x y _ hxy hα => cap_double_fails x y hxy hα

theorem constrained_minimizer : ConstrainedMinimizerFails := constrained_minimizer_fails

theorem distance_factor : DistanceFactorFails := distance_factor_fails

theorem gradient_bound_corrected : GradientBound := fun _ _ _ _ _ _ _ hd hl hL₀ hL hf hm x =>
  gradient_bound hd hl hL₀ hL hf hm x

theorem sublevel_strongly_convex : SublevelStronglyConvex :=
  fun _ _ _ _ _ _ _ _ _ _ _ hd hl hs hK hLK hμ hconv hlow hgrad hsmooth hN =>
    sublevel_stronglyConvex hd hl hs hK hLK hμ hconv hlow hgrad hsmooth hN

theorem sublevel_paper_constant : SublevelGeodesicStronglyConvex :=
  fun _ _ _ _ _ _ hs hL hμ hsmooth hconv hmin =>
    sublevel_geodesicStronglyConvex hs hL hμ hsmooth hconv hmin

theorem sphere_balls : SphereBallsStronglyConvex := fun _ _ _ p _ hρ hρπ =>
  cap_ball_stronglyConvex p hρ hρπ

theorem hyperbolic_balls : HyperbolicBallsStronglyConvex := fun p _ hρ =>
  hyperbolic_ball_stronglyConvex p hρ

theorem double_scaling_all : DoubleScaling := fun _ _ _ _ w _ _ hC hα hx hv hmax ht =>
  double_scaling hC hα hx w hv hmax ht

theorem double_approx_half : DoubleApprox := fun _ _ _ hsymm hC hα => double_approx hsymm hC hα

theorem residual_growth_of_max : ResidualGrowthOfMax := fun _ _ _ _ hCr h =>
  residualGrowth_of_max hCr h

theorem double_scaling_limit_one : DoubleScalingLimit :=
  fun _ _ _ _ _ w _ hC hα hgrowth hx hv hmax => double_scaling_limit hC hα hgrowth hx w hv hmax

theorem flat_scaling_full : FlatScaling := fun _ _ hC hα hflat => flat_scaling hC hα hflat

theorem rfw_linear_rate : RFWLinear :=
  fun _ _ _ _ _ _ _ _ hC hf hs hL hα hc hgrad hscal hxstar hmin hx0 hrun n =>
    rfw_linear hC hf hs hL hα hc hgrad hscal hxstar hmin hx0 hrun n

theorem rfw_double_rate : RFWDoubleLinear :=
  fun _ _ _ _ _ _ _ _ _ _ hC hf hs hL hα hc hgrad hdouble hgrowth hxstar hmin hη1 hx0 hrun n =>
    rfw_double_linear hC hf hs hL hα hc hgrad hdouble hgrowth hxstar hmin hη1 hx0 hrun n

theorem minimizer_exists_compact : MinimizerExists :=
  fun _ _ _ _ hC hne hf hs => minimizer_exists hC hne hf hs

theorem oracle_exists_compact : OracleExists := fun _ grad L _ hC hne hcont =>
  ⟨fun w => lmo_exists hC hne w hcont, rfw_step_exists hC hne grad L hcont⟩

theorem rfw_run_exists_compact : RFWRunExists :=
  fun _ grad L x₀ hC hne hcont => rfw_run_exists hC hne grad L hcont x₀

theorem log_continuous_nonpos : LogContinuousNonpos :=
  fun _ x hL hκ => continuous_logMap_of_nonpos hL hκ x

theorem rfw_linear_on_compact : RFWLinearCompact :=
  fun _ _ _ _ _ _ _ hC hne hconv hf hs hL hα hc hgrad hscal hcont hx₀ =>
    rfw_linear_compact hC hne hconv hf hs hL hα hc hgrad hscal hcont hx₀

theorem sphere_residual_nonzero : SphereResidual := fun x w hw => sphere_residual x w hw

theorem printed_exit : PrintedExitFails := fun x₀ p hp => printed_exit_fails x₀ p hp

theorem exit_time_cap : ExitTime := fun x x₀ p _ hp hr hx => exit_time x x₀ p hp hr hx

theorem lmo_plane_reduction : LMOPlane := fun x x₀ _ v z hr hx hv hnd hz =>
  lmo_plane x x₀ hr hx v hv hnd z hz

theorem lmo_cap_all : LMOCap :=
  fun x x₀ _ v z hr hx hv hz => lmo_cap x x₀ hr hx v hv z hz

theorem hyp_exit_time_ball : HypExitTime :=
  fun x x₀ _ _ hp hx => hyp_exit_time x x₀ hp hx

theorem hyp_lmo_ball : HypLMO :=
  fun x x₀ _ _ z hx hv hz => hyp_lmo x x₀ hx hv z hz
-- DOCS_END_MAIN

end Lemmata.RiemannianStronglyConvexSets
