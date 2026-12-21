module

public import Lemmata.RiemannianGD.Statement
public import Lemmata.RiemannianGD.Proof.Complexity
public import Lemmata.RiemannianGD.Proof.Subgradient
public import Lemmata.RiemannianGD.Proof.ProxMethod
public import Lemmata.RiemannianGD.Proof.SaddleMethod
public import Lemmata.RiemannianGD.Proof.Moreau
public import Lemmata.RiemannianGD.Proof.Composite
public import Lemmata.RiemannianGD.Proof.Reductions
public import Lemmata.RiemannianGD.Proof.SphereArc
public import Lemmata.RiemannianGD.Proof.Compact
public import Lemmata.RiemannianGD.Proof.MoreauSphere

@[expose] public section

/-!
# Riemannian gradient descent: the results

Each theorem proves the proposition of the same name in `Statement.lean`.
-/

namespace Lemmata.RiemannianGD

open Lemmata.Riemannian

-- DOCS_BEGIN_MAIN
theorem rgd_run_exists : RGDRunExists := fun grad η x₀ =>
  exists_run (fun _ x => -(η • grad x)) x₀

theorem step_inequality : StepInequality :=
  fun _ hU _ _ _ _ _ _ _ _ _ hc hs hy hy' hσ hstep hlam hζ =>
    step_inequality_aux hU hc hs hy hy' hσ hstep hlam hζ

theorem rgd_bounded : RGDBounded :=
  fun _ hU _ _ _ _ _ _ _ _ hc hs hmin hL hη hlam hζ hrun hx0 hstart t =>
    ⟨rgd_mem_closedBall hU hc hs hmin hL hη hlam hζ hrun hx0 hstart t,
      rgd_antitone hU hc hs hmin hL hη hlam hζ hrun hx0 hstart (Nat.le_succ t),
      rgd_rate hU hc hs hmin hL hη hlam hζ hrun hx0 hstart t⟩

theorem rgd_linear_rate : RGDLinear :=
  fun _ hU _ _ _ _ _ _ _ _ _ hc hs hmin hL hη hlam hζ hrun hx0 hstart hμ hsc t =>
    rgd_linear hU hc hs hmin hL hη hlam hζ hrun hx0 hstart hμ hsc t

theorem rgd_fejer_monotone : RGDFejer :=
  fun _ hU _ _ _ _ _ _ _ hc hs hmin hL hη hζ hrun hx0 t =>
    rgd_fejer hU hc hs hmin hL hη hζ hrun hx0 t

theorem zeta_golden : ZetaGolden := fun κ _ hR =>
  ⟨zeta_golden_le κ hR, one_add_golden_mul_sq_le (one_le_zeta κ hR)⟩

theorem rgd_iterates : RGDIterates := fun _ hU _ _ _ _ _ _ hL hc hs hg hrun hx0 t =>
  rgd_one_mem hU hL hc hs hg hrun hx0 t

theorem rgd_rate_convex : RGDRate := fun _ hU _ _ _ _ _ _ hL hc hs hg hrun hx0 t =>
  rgd_one_rate hU hL hc hs hg hrun hx0 t

theorem rgd_complexity : RGDComplexity :=
  fun _ hU _ _ _ _ _ _ _ hL hε hc hs hg hrun hx0 _ ht =>
    rgd_one_complexity hU hL hc hs hg hrun hx0 hε ht

theorem rgd_stronglyConvex : RGDStronglyConvex :=
  fun _ hU _ _ _ _ _ _ _ hL hμ hc hs hsc hg hrun hx0 t =>
    rgd_one_linear hU hL hc hs hg hrun hx0 hμ hsc t

theorem rgd_stronglyConvex_complexity : RGDStronglyConvexComplexity :=
  fun _ hU _ _ _ _ _ _ _ _ hL hμ hε hc hs hsc hg hrun hx0 _ ht =>
    rgd_one_linear_complexity hU hL hμ hc hs hsc hg hrun hx0 hε ht

theorem rgd_initialGap : RGDInitialGap :=
  fun _ hU _ _ _ _ _ _ _ _ hL hc1 hC hc hs hg hrun hx0 hgap t =>
    ⟨rgd_one_mem_of_gap hU hL hc1 hC hc hs hg hrun hx0 hgap t,
      rgd_one_rate_of_gap hU hL hc1 hC hc hs hg hrun hx0 hgap t⟩

theorem rgd_initialGap_stronglyConvex : RGDInitialGapStronglyConvex :=
  fun _ hU _ _ _ _ _ _ _ _ _ hL hc1 hC hμ hc hs hsc hg hrun hx0 hgap t =>
    rgd_one_linear_of_gap hU hL hc1 hC hc hs hg hrun hx0 hgap hμ hsc t

theorem rgd_hyperbolic : RGDHyperbolic :=
  fun κ hU f _ L R xs x hL hc hs hg hrun hx0 hgap t => by
    have h17 : (√17 : ℝ) ^ 2 = 17 := Real.sq_sqrt (by norm_num)
    have h0 : (0 : ℝ) ≤ √17 := Real.sqrt_nonneg 17
    have hc1 : (1 : ℝ) < 4 + √17 := by linarith
    have hC : (8 : ℝ) * (4 + √17) + 1 ≤ (4 + √17) ^ 2 := by nlinarith
    have hgap' : zeta κ R * (f (x 0) - f xs) ≤ 8 * L * R ^ 2 / 2 := by linarith
    exact ⟨rgd_one_mem_of_gap hU hL hc1 hC hc hs hg hrun hx0 hgap' t,
      rgd_one_rate_of_gap hU hL hc1 hC hc hs hg hrun hx0 hgap' t⟩

theorem rgd_hyperbolic_space : RGDHyperbolicSpace := by
  intro V _ _ s _ f grad L R xs x₀ hL hc hs hg hx0
  obtain ⟨x, hx, hrun⟩ := rgd_run_exists grad (1 / L) x₀
  have hU : CosineUpper (ConstantCurvature.Scaled s (ConstantCurvature.Hyperbolic V))
      (-(1 / s ^ 2)) :=
    (ConstantCurvature.hyperbolic_curvature s _ _ le_rfl le_rfl).1
  have hx0' : dist (x 0) xs ≤ R := hx ▸ hx0
  exact ⟨x, hx, hrun, fun t => ⟨rgd_iterates _ hU f grad L R xs x hL hc hs hg hrun hx0' t,
    rgd_rate_convex _ hU f grad L R xs x hL hc hs hg hrun hx0' t⟩⟩

theorem rgd_zeta : RGDZeta := fun _ hU _ _ _ _ _ _ hL hc hs hg hrun hx0 t =>
  ⟨rgd_zeta_mem hU hL hc hs hg hrun hx0 t, rgd_zeta_rate hU hL hc hs hg hrun hx0 t⟩

theorem rgd_zeta_stronglyConvex : RGDZetaStronglyConvex :=
  fun _ hU _ _ _ _ _ _ _ hL hμ hc hs hsc hg hrun hx0 t =>
    rgd_zeta_linear hU hL hc hs hg hrun hx0 hμ hsc t

theorem rgd_zeta_steps : RGDZetaComplexity :=
  fun _ hU _ _ _ _ _ _ _ hL hε hc hs hg hrun hx0 _ =>
    ⟨fun ht => rgd_zeta_complexity hU hL hc hs hg hrun hx0 hε ht,
      fun _ hμ hsc ht => rgd_zeta_linear_complexity hU hL hμ hc hs hsc hg hrun hx0 hε ht⟩

theorem subgradient_method : SubgradientMethod :=
  fun _ hU _ _ _ _ _ _ _ _ hX hc hmin hG hη hN0 hrun hx0 hN =>
    ⟨fun _ ht => subgradient_mem hU hc hmin hG hη hrun hx0 hN ht,
      subgradient_average hU hX hc hmin hG hη hN0 hrun hx0 hN⟩

theorem subgradient_rate_average : SubgradientRate :=
  fun _ hU _ _ _ _ _ _ _ hX hc hmin hG hG0 hR hN0 hrun hx0 =>
    ⟨fun _ ht => subgradient_mem_of_step hU hc hmin hG hG0 hR hN0 hrun hx0 ht,
      subgradient_rate hU hX hc hmin hG hG0 hR hN0 hrun hx0⟩

theorem subgradient_steps : SubgradientComplexity :=
  fun _ hU _ _ _ _ _ _ _ _ hX hc hmin hG hG0 hR hN0 hε hrun hx0 hN =>
    subgradient_complexity hU hX hc hmin hG hG0 hR hN0 hrun hx0 hε hN

theorem rppa_monotone : RPPAMonotone :=
  fun _ _ hU hL _ _ _ _ _ _ hX hf hzs hmin hη hp h0 hπ hδ t =>
    rppa_dist_le hU hL hX hf hzs hmin hη hp h0 hπ hδ t

theorem rppa_rate_exact : RPPARate :=
  fun _ _ hU hL _ _ _ _ _ _ _ hX hf hμ hzs hmin hη hp hz0 h0 hπ hδ t =>
    (rppa_rate hU hL hX hf hμ hzs hmin hη hp hz0 h0 hπ hδ t).2

theorem prox_step_inexact : ProxStepInexact :=
  fun _ hL _ _ _ _ _ _ _ _ hD hπ hβ0 hβ hΔ hcrit =>
    prox_step_inexact_aux hL hD hπ hβ0 hβ hΔ hcrit

theorem rippa_variational : RIPPAVariational :=
  fun _ hL _ _ _ _ _ _ _ hη hR hπ hδ h0 hfej hobt hc1 hc2 hvi t =>
    rippa_vi_convex hL hη hR hπ hδ h0 hfej hobt hc1 hc2 hvi t

theorem rippa_variational_strongly : RIPPAVariationalStrongly :=
  fun _ hL _ _ _ _ _ _ _ _ hη hμ hR hπ hδ h0 hfej hobt hc1 hc2 hvi t =>
    have h := rippa_vi_strongly hL hη hμ hR hπ hδ h0 hfej hobt hc1 hc2 hvi t
    ⟨h.1.2, h.2⟩

theorem rippa_variational_nonpos : RIPPAVariationalNonpos :=
  fun _ hL hκ _ _ _ _ _ _ _ hη h0 =>
    ⟨fun hc2 hvi t => rippa_vi_convex_of_nonpos hL hκ hη h0 hc2 hvi t,
      fun hμ hc2 hvi t =>
        have h := rippa_vi_strongly_of_nonpos hL hκ hη hμ h0 hc2 hvi t
        ⟨h.1.2, h.2⟩⟩

theorem rippa_comparator : RIPPAComparator :=
  fun _ hL hκ _ _ _ _ _ _ hη hc2 hvi hB t =>
    rippa_vi_comparator_of_nonpos hL hκ hη hc2 hvi hB t

theorem rippa_min_convex : RIPPAConvex :=
  fun _ _ hU hL _ _ _ _ _ _ _ _ hX hball hf hmin hη hR hπ hδ h0 hp hsub hc1 hc2 =>
    ⟨fun t => rippa_convex hU hL hX hball hf hmin hη hR hπ hδ h0 hp hsub hc1 hc2 t,
      fun _ hN => rippa_convex_average hU hL hX hball hf hmin hη hR hπ hδ h0 hp hsub hc1 hc2
        hN⟩

theorem rippa_min_stronglyConvex : RIPPAStronglyConvex :=
  fun _ _ hU hL _ _ _ _ _ _ _ _ _ hX hball hf hmin hη hR hμ hπ hδ h0 hp hsub hc1 hc2 t =>
    ⟨rippa_stronglyConvex hU hL hX hball hf hmin hη hR hμ hπ hδ h0 hp hsub hc1 hc2 t,
      fun hμ0 hR0 _ hε ht => rippa_stronglyConvex_complexity hU hL hX hball hf hmin hη hR0 hμ0
        hπ hδ h0 hp hsub hc1 hc2 hε ht⟩

theorem rppa_saddle : RPPASaddle :=
  fun _ _ _ hM hN hLM hLN _ _ _ _ _ _ _ hX hY hf hzs hη hp h0 hπ hδ t =>
    rppa_saddle_dist_le hM hN hLM hLN hX hY hf hzs hη hp h0 hπ hδ t

theorem rippa_saddle : RIPPASaddle :=
  fun _ _ _ hM hN hLM hLN _ _ _ _ _ _ _ _ _ hX hY hball hf hzs hη hR hπ hδ h0 hp hsub hc1
      hc2 =>
    ⟨fun t => rippa_saddle_convex hM hN hLM hLN hX hY hball hf hzs hη hR hπ hδ h0 hp hsub hc1
        hc2 t,
      fun _ hn => rippa_saddle_average hM hN hLM hLN hX hY hball hf hzs hη hR hπ hδ h0 hp hsub
        hc1 hc2 hn⟩

theorem rippa_saddle_stronglyConvex : RIPPASaddleStrongly :=
  fun _ _ _ hM hN hLM hLN _ _ _ _ _ _ _ _ _ _ _ _ hX hY hball hf hzs hη hR hμ hπ hδ h0 hp
      hzs' hsub hc1 hc2 t =>
    ⟨rippa_saddle_strongly hM hN hLM hLN hX hY hball hf hzs hη hR hμ hπ hδ h0 hp hzs' hsub
        hc1 hc2 t,
      fun hμ0 hR0 _ hε ht => rippa_saddle_strongly_complexity hM hN hLM hLN hX hY hball hf hzs
        hη hR0 hμ0 hπ hδ h0 hp hzs' hsub hc1 hc2 hε ht⟩

theorem rippa_saddle_approximate : RIPPASaddleApprox :=
  fun _ hLM hLN hκ _ _ _ _ _ _ _ _ _ hX hY hf hzs hη hR h0 hz hsub hc2 hρ _ hn =>
    rippa_saddle_approx hLM hLN hκ hX hY hf hzs hη hR h0 hz hsub hc2 hρ hn

theorem moreau_value : MoreauValue := fun _ _ _ _ _ hp => moreauEnvelope_eq hp

theorem moreau_smooth : MoreauSmooth := fun _ hU _ _ _ _ _ _ _ hη hp hq =>
  moreau_smooth_aux hU hη hp hq

theorem moreau_smoothOn : MoreauSmoothOn := fun _ hU _ _ _ _ _ _ hη hprox hD =>
  moreau_gSmoothOn hU hη hprox hD

theorem moreau_gradLipschitz : MoreauGradLipschitz :=
  fun _ _ hU hL hH hκ _ _ _ _ _ _ _ _ hX hf hη hp hq hDx hDy =>
    moreau_grad_lipschitz_aux hU hL hH hκ hX hf hη hp hq hDx hDy

theorem moreau_gradient : MoreauGradient :=
  fun _ _ hU hL hH hκ _ _ _ _ _ _ _ _ hX hf hη hp hq hDp hDx hDy =>
    moreau_gradient_aux hU hL hH hκ hX hf hη hp hq hDp hDx hDy

theorem moreau_proximal_is_gd : MoreauProximalIsGD := fun _ prox z hη =>
  isRGDRun_moreau_iff hη prox z

theorem composite_step : CompositeStep :=
  fun _ _ _ _ _ _ _ _ _ _ hX hc hs hL hF hμ hxs hmin hx hstep hα =>
    composite_step_aux hX hc hs hL hF hμ hxs hmin hx hstep hα

theorem composite_rate : CompositeRate :=
  fun _ _ _ _ _ _ _ _ hX hc hs hL hF hμ hxs hmin hx0 hrun t =>
    ⟨composite_contraction hX hc hs hL hF hμ hxs hmin (composite_mem hx0 hrun t) (hrun t),
      composite_rate_aux hX hc hs hL hF hμ hxs hmin hx0 hrun t,
      fun _ hε ht => composite_complexity_aux hX hc hs hL hF hμ hxs hmin hx0 hrun hε ht⟩

theorem prox_error : ProxError := fun _ _ hH _ _ _ _ _ _ _ hη hstat hlip hD hπ =>
  prox_error_le hH hη hstat hlip hD hπ

theorem prox_criterion : ProxCriterion :=
  fun _ _ hH _ _ _ _ _ _ _ _ _ _ hη hC hΔ hβ hstat hlip hD hπ hCK hdist =>
    prox_criterion_aux hH hη hC hΔ hβ hstat hlip hD hπ hCK hdist

theorem composite_prox : CompositeProx :=
  fun _ hLow _ _ _ _ _ _ _ _ hX hL hc hs hz hp hD hπ hδ hpmin hstat hy0 hrun s =>
    composite_prox_aux hLow hX hL hc hs hz hp hD hπ hδ hpmin hstat hy0 hrun s

theorem composite_implements : CompositeImplements :=
  fun _ _ hLow hH _ _ _ _ _ _ _ _ _ _ _ hX hL hc hlip hz hp hD hπ hδ hpmin hstat hy0 hrun
      hC hC4 hΔ hβ hCK _ hs' =>
    composite_implements_aux hLow hH hX hL hc hlip hz hp hD hπ hδ hpmin hstat hy0 hrun hC
      hC4 hΔ hβ hCK hs'

theorem regularized_reduction_thm : RegularizedReduction :=
  fun _ _ _ _ _ hR hε hh _ hx => regularized_reduction hR hε hh hx

theorem regularized_distance : RegularizedDistance :=
  fun _ _ _ _ _ _ hR hε hh hs => regularized_dist hR hε hh hs

theorem regularized_constants_thm : RegularizedConstants :=
  fun _ _ _ _ _ _ _ _ _ _ _ hU hL hε hR hXD hD hπ hs hc =>
    regularized_constants hU hL hε hR hXD hD hπ hs hc

theorem karcher_mean : KarcherMean := fun _ _ _ _ _ _ _ hU hL hκ hX hn hy hmin hp =>
  karcher_mem hU hL hκ hX hn _ hy hmin hp

theorem sphere_arc_prox : SphereArcProx := fun e₁ e₂ e₃ h1 h2 h3 h12 h13 h23 =>
  sphere_arc_prox_aux e₁ e₂ e₃ h1 h2 h3 h12 h13 h23

theorem proximal_exists_thm : ProximalExists :=
  fun _ _ _ z hX hne hh => proximal_exists hX hne hh _ z

theorem projection_exists_thm : ProjectionExists := fun _ x hX hne => projection_exists hX hne x

theorem composite_exists_thm : CompositeExists :=
  fun _ _ gf _ L x hL hκ hX hne hg => composite_exists hL hκ hX hne gf hg L x

theorem danskin_thm : DanskinTheorem :=
  fun _ _ _ _ _ _ _ hY hys hφ hatt hφx huniq husc hK hGc hexp =>
    danskin_aux hY hys hφ hatt hφx huniq husc hK hGc hexp

theorem danskin_printed : DanskinPrinted := danskin_printed_fails_aux

theorem moreau_gradient_positive : MoreauGradientCurved :=
  fun _ _ _ _ _ _ _ _ _ hU hL hXc hl hη hp huniq hD hr hπ hlog =>
    moreau_gradient_curved_aux hU hL hXc hl hη hp huniq hD hr hπ hlog

theorem prox_unique_thm : ProxUnique :=
  fun _ _ _ _ _ _ _ _ _ hL hX hη hf hD hπ hν hp hq => prox_unique_aux hL hX hη hf hD hπ hν hp hq

theorem moreau_gradient_counterexample : MoreauGradientFails :=
  fun e₁ e₂ e₃ h1 h2 h3 h12 h13 h23 => moreau_gradient_fails_pkg e₁ e₂ e₃ h1 h2 h3 h12 h13 h23

theorem moreau_gradient_on_caps : MoreauGradientCap :=
  fun _ _ _ _ _ _ _ _ hX hl hη hp huniq => moreau_gradient_cap_aux hX hl hη hp huniq
-- DOCS_END_MAIN

end Lemmata.RiemannianGD
