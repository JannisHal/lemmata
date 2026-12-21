module

public import Lemmata.RiemannianMinMax.AbsoluteStatement
public import Lemmata.RiemannianMinMax.Proof.AbsoluteRate
public import Lemmata.RiemannianMinMax.Proof.AbsoluteExistence
public import Lemmata.RiemannianMinMax.Proof.BestResponse
public import Lemmata.RiemannianMinMax.Proof.Gaps
public import Lemmata.RiemannianMinMax.Proof.Examples
public import Lemmata.RiemannianMinMax.Proof.ProjectedRate
public import Lemmata.RiemannianMinMax.Proof.SmoothProx
public import Lemmata.RiemannianMinMax.Proof.Sion
public import Lemmata.RiemannianMinMax.Proof.RCEG
public import Lemmata.RiemannianMinMax.Proof.RABR
public import Lemmata.RiemannianMinMax.Proof.RelativeProx
public import Lemmata.RiemannianMinMax.Proof.Regularization
public import Lemmata.RiemannianMinMax.Proof.RammaEnvelopes
public import Lemmata.RiemannianMinMax.Proof.Ramma.Output
public import Lemmata.RiemannianMinMax.Proof.Ramma.Precision
public import Lemmata.RiemannianMinMax.Proof.Ramma.SliceRates
public import Lemmata.RiemannianMinMax.Proof.WeakMoreau
public import Lemmata.RiemannianMinMax.Proof.PRGDProx
public import Lemmata.RiemannianMinMax.Proof.Ramma.Curved

public section

namespace Lemmata.RiemannianMinMax

-- DOCS_BEGIN_MAIN
/-- **Lemma 19.** Compress a finite strict cover to one separating slice. -/
theorem finite_slice_separation : FiniteSliceSeparation := by
  intro M _ T _ _ _ N _ S _ _ _ X Y f hY hne hl hq hu hc a b hab s hs h
  exact Proof.finite_slice_separation_aux hY hne hl hq hu hc hab s hs h

/-- **Theorem 3.** A saddle point exists under compact anchor sublevels and superlevels. -/
theorem geodesic_sion : GeodesicSion := by
  intro M _ T _ _ _ N _ S _ _ _ X Y f hY hl hq hu hc x₀ hx₀ y₀ hy₀ hL hU
  exact Proof.geodesic_sion_aux hY hl hq hu hc hx₀ hy₀ hL hU

/-- The two extended-real minimax values equal the finite payoff at a saddle point. -/
theorem saddle_ereal_values : SaddleERealValues := fun h => Proof.saddle_ereal_values_aux h

/-- A positive quadratic support bounds closed sublevels in a proper metric space. -/
theorem compact_sublevel_of_strong_support : CompactSublevelOfStrongSupport := by
  intro M _ T _ _ _ _ X g μ hμ hX hl a v h b
  exact Proof.compact_sublevel_of_strong_support_aux hμ hX hl h b

/-- **Corollary 4.** On each side use compactness or a positive quadratic anchor support. -/
theorem geodesic_sion_convex_concave : GeodesicSionConvexConcave := by
  intro M _ T _ _ _ N _ S _ _ _ X Y f hX hY hf hl hu x₀ hx₀ y₀ hy₀ h₁ h₂
  exact Proof.geodesic_sion_convex_concave_aux hX hY hf hl hu hx₀ hy₀ h₁ h₂

/-- The corrected round comparison retains the probe penalty and curvature slack. -/
theorem rceg_step_bound : RCEGStepBound := by
  intro M _ T _ _ _ κmin κmax D η L μ hU hL hη hπ g x v y p hD hstep hLip gap hgap
  exact rceg_step_aux hU hL hη hπ hD hstep hLip hgap

/-- **Proposition 5.** Radius control and squared-distance contraction for RCEG. -/
theorem rceg_saddle_rate : RCEGSaddleRate := by
  intro M _ T _ _ _ N _ S _ _ _ κmin κmax D η L μ r hU hL hη hL₀ hμ hr hD hπ ha
    X Y f gx gy s hs hz hB hLip hcx hcy K x v hinit hrun
  exact rceg_saddle_rate_aux hU hL hη hL₀ hμ hr hD hπ ha hs hz hB hLip hcx hcy hinit hrun

/-- **Proposition 5, convex case.** The comparator gap of the uniform probe average. -/
theorem rceg_saddle_average : RCEGSaddleAverage := by
  intro M _ T _ _ _ N _ S _ _ _ κmin κmax D η L r hU hL hη hL₀ hr hD hπ ha
    X Y f gx gy s hs hz hB hX hY hLip hcx hcy K x v hinit hrun
  exact rceg_saddle_average_aux hU hL hη hL₀ hr hD hπ ha hs hz hB hX hY hLip hcx hcy hinit hrun

/-- Finite RCEG runs exist with an exponential map. -/
theorem rceg_exists : RCEGExists := by
  intro M _ T _ _ _ _ g η x₀ N
  exact rceg_exists_aux g η x₀ N

/-- **Lemma 20.** A strongly convex lower model from an absolute proximal tolerance. -/
theorem absolute_prox_model : AbsoluteProxModel := by
  intro M _ T _ _ _ κ hL hκ X f μ γ ε' hX hμ hγ hf x q y p hprox hp
  exact absolute_prox_model_aux hL hκ hX hμ hγ hf hprox hp

/-- **Lemma 21.** The weighted change of base for the absolute-error mirror update. -/
theorem riemacon_sc_transport : RiemaconSCTransport := by
  intro M _ T _ _ _ κmin κmax hU hL hH hκ D ξ K c hD hξ hK hc hscale hs yp x y p w hx hp hy
  exact riemaconSC_transport_aux hU hL hH hκ hD hξ hK hc hscale hs hx hp hy

/-- The perturbed Lyapunov inequality for one round. -/
theorem riemacon_sc_lyapunov : RiemaconSCLyapunov := by
  intro M _ T _ _ _ κmin κmax hU hL hH hκ γ μ D ξ ε' hγ hμ hD hξ hK X hX hdiam f hf
    yp x q y p hyp hp w w' K c hstep
  exact riemaconSC_step_aux hU hL hH hκ hγ hμ hD hξ hK hX hdiam hf hyp hp hstep

/-- The full finite-horizon gap bound with an explicit error floor. -/
theorem riemacon_sc_rate : RiemaconSCAbsoluteRate := by
  intro M _ T _ _ _ κmin κmax hU hL hH hκ γ μ D ξ ε' hγ hμ hD hξ hK hε' X hX hdiam f hf
    p hp N x q y w hrun
  exact riemaconSC_rate_aux hU hL hH hκ hγ hμ hD hξ hK hε' hX hdiam hf hp hrun

/-- **Theorem 7.** The stated absolute tolerance and round bound suffice. -/
theorem riemacon_sc_accuracy : RiemaconSCAccuracy := by
  intro M _ T _ _ _ κmin κmax hU hL hH hκ γ μbar D ξ ε hγ hμ hD hξ hε X hX hdiam f hf
    p hp N x q y w μ K c hrun hN
  exact riemaconSC_accuracy_capped_aux hU hL hH hκ hγ hμ hD hξ hε hX hdiam hf hp hrun hN

/-- Finite exact runs exist on compact sets with a continuous objective. -/
theorem riemacon_sc_exact_run : RiemaconSCExists := by
  intro M _ T _ _ _ _ X f γ μ D ξ ε' hX hf hε' x₀ hx₀ N
  exact riemaconSC_exact_run_aux hX hf hε' hx₀ N

/-- The proximal objective's first-order moduli use a radius from the center. -/
theorem smooth_prox_fields : SmoothProxFields := Proof.smooth_prox_fields_aux

/-- A projected run with the logarithmic inner budget meets the absolute proximal test. -/
theorem prgd_absolute_prox : PRGDAbsoluteProx := Proof.prgd_absolute_prox_aux

/-- **Corollary 8.** Accuracy for smooth Riemacon-SC with finite projected inner runs. -/
theorem riemacon_sc_projected_accuracy : RiemaconSCProjectedAccuracy := Proof.riemaconSC_projected_accuracy_aux

/-- Existence of finite projected inner runs nested in Riemacon-SC on compact sets. -/
theorem riemacon_sc_projected_exists : RiemaconSCProjectedExists := Proof.riemaconSC_projected_exists_aux

/-- **Lemma 40.** The minimizing response is `L/μ`-Lipschitz. -/
theorem min_response_dist_le : MinResponseDist := Proof.min_response_dist

/-- **Lemma 40.** The maximizing response is `L/μ`-Lipschitz. -/
theorem max_response_dist_le : MaxResponseDist := Proof.max_response_dist

/-- **Lemmas 36 and 40.** A finite upper value inherits the strong convexity of the slices. -/
theorem upper_value_strongly_convex : UpperValueStronglyConvex := Proof.upper_value_strongly_convex

/-- **Lemma 40.** A finite lower value inherits the strong concavity of the slices. -/
theorem lower_value_strongly_concave : LowerValueStronglyConcave := Proof.lower_value_strongly_concave

/-- **Lemma 36, attainment.** A nonempty compact superlevel set suffices for this slice. -/
theorem upper_value_attained : UpperValueAttained := Proof.upper_value_attained

/-- Sup-compactness at one slice does not guarantee attainment on other slices. -/
theorem one_slice_sup_compact_counterexample : OneSliceSupCompactCounterexample :=
  Proof.one_slice_sup_compact_counterexample

/-- **Lemma 11(i).** The duality gap splits into two nonnegative one-sided gaps. -/
theorem gap_decomposition : GapDecomposition := Proof.gap_decomposition

/-- A bound on the gap is equivalent to the two-sided approximate saddle condition. -/
theorem approx_saddle_iff_gap : ApproxSaddleIffGap := Proof.approx_saddle_iff_gap

/-- **Lemma 11(ii).** The one-sided gaps bound the squared distances to a saddle point. -/
theorem gap_controls_distance : GapControlsDistance := Proof.gap_controls_distance

/-- **Lemma 11(iii).** One small gap and one accurate response bound both distances. -/
theorem approx_min_response_distance : ApproxMinResponseDistance := Proof.approx_min_response_distance

/-- **Lemma 11(iv).** The distances to a saddle point bound the gap under slice Lipschitz bounds
and response sensitivity estimates. -/
theorem distance_controls_gap : DistanceControlsGap := Proof.distance_controls_gap

/-- The projected step comparison includes the squared projection residual. -/
theorem prgd_step_model : PRGDStepModel := Proof.projected_step_model

/-- **Lemma 25.** The warm-start bound depends on the unprojected displacement. -/
theorem prgd_warm_start : PRGDWarmStart := Proof.projected_step_gap

/-- **Proposition 6.** A projected round contracts by `1 - min{1, η μ/ζ_R}`. -/
theorem prgd_step_contract : PRGDStepContract := Proof.projected_step_contract

/-- **Proposition 6.** The finite-horizon geometric rate, from either gap or distance. -/
theorem prgd_rate : PRGDRate := Proof.prgd_run_rate

/-- **Proposition 6.** Two sufficient iteration budgets for a given accuracy. -/
theorem prgd_accuracy : PRGDAccuracy := Proof.prgd_run_accuracy

/-- A radius bound from the initial gradient, the feasible radius and gradient Lipschitzness. -/
theorem prgd_trial_radius : PRGDTrialRadius := Proof.prgd_trial_radius_of_lipGrad

/-- Every finite projected run can be realized on a compact set if the exponential map exists. -/
theorem prgd_exists : PRGDExists := Proof.prgd_run_exists

/-- Projected gradient descent reaches the criteria of the inexact proximal point method of
the entry on gradient descent and the proximal point method. -/
theorem prgd_implements_prox : PRGDImplementsProx :=
  fun hU hLow hH hκ _ _ _ _ _ _ _ _ _ _ _ hX hL hc hlip hz hp hD hstat _ _ _ hrun hx0 hR htrial hC
    hC4 hΔ hβ hCK hN =>
  prgd_implements hU hLow hH hκ hX hL hc hlip hz hp hD hstat hrun hx0 hR htrial hC hC4 hΔ hβ
    hCK hN
-- DOCS_END_MAIN

end Lemmata.RiemannianMinMax
