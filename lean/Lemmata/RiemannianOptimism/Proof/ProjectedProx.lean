module

public import Lemmata.RiemannianOptimism.ProjectedDefs
public import Lemmata.RiemannianOptimism.Proof.Stopping

public section

namespace Lemmata.RiemannianOptimism

open Lemmata.Riemannian Lemmata.RiemannianMinMax Lemmata.RiemannianAcceleration

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

private theorem prgd_factor_mono {κ s γ R Q : ℝ} (hs : 0 ≤ s) (hγ : 0 ≤ γ) (hR : 0 ≤ R) (hRQ : R ≤ Q) :
    1 - prgdFraction κ R s γ⁻¹ ≤ 1 - prgdFraction κ Q s γ⁻¹ := by
  apply sub_le_sub_left
  apply min_le_min_left
  exact div_le_div_of_nonneg_left (mul_nonneg hs (inv_nonneg.mpr hγ)) (zeta_pos _ hR) (zeta_mono _ hR hRQ)

/-- Relative proximal accuracy using the observed trials. Its upper bound depends only on
the gradient at the center, a Lipschitz bound and a feasible radius. -/
theorem projected_prox_relative {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hLow : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {h : M → ℝ} {gh : ∀ a, T a}
    {γ L D : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hc : GConvexOn X h gh) (hlip : GLipschitzGradOn X gh L) {x q : M}
    (hB : ∀ a ∈ X, dist a x ≤ D) (hq : IsProximalPoint X h γ x q)
    {N : ℕ} {u z : ℕ → M} (hrun : IsProjectedProxRun X gh κmin L D γ x N u z) : (
    let s := projectedProxStep κmin L D γ
    let R := s * (‖gh x‖ + L * D + D / γ)
    let C n := projectedProxCoefficient κmin s γ u z n
    ∀ n < N, 0 ≤ C n ∧ C n ≤ (1 - prgdFraction κmin R s γ⁻¹) ^ n * (zeta κmin R / (2 * s)) ∧
      proxValue h γ x (u (n + 1)) - proxValue h γ x q ≤ C n * dist x q ^ 2) := by
  intro s R C n hn
  let L' := L + zeta κmin D / γ
  have hL' : 0 < L' := add_pos_of_nonneg_of_pos hL (div_pos (zeta_pos _ hD) hγ)
  have hs : 0 < s := inv_pos.mpr hL'
  have hsL : s * L' ≤ 1 := (inv_mul_cancel₀ hL'.ne').le
  have hμ := inv_nonneg.mpr hγ.le
  have hR₀ : 0 ≤ R := by dsimp [R]; positivity
  have hx : x ∈ X := hrun.1 ▸ hrun.2.1
  have htrial (k : ℕ) (hk : k < N) : dist (u k) (z k) ≤ R := by
    have hu := hrun.2.mem hk.le
    rw [(hrun.2.2 k hk).trial_dist hs.le]
    apply mul_le_mul_of_nonneg_left _ hs.le
    have ht := norm_sub_le (gh (u k)) (γ⁻¹ • logMap (u k) x)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hμ, norm_logMap] at ht
    have hg := norm_grad_le_of_lipschitz hlip hx hu
    have hg' := hg.trans (add_le_add_left (mul_le_mul_of_nonneg_left (hB _ hu) hL) ‖gh x‖)
    have hh := add_le_add hg' (mul_le_mul_of_nonneg_left (hB _ hu) hμ)
    simpa [proximalGrad, div_eq_mul_inv, mul_comm γ⁻¹, add_comm (L * D) ‖gh x‖] using ht.trans hh
  have hFx := smooth_prox_fields hU hLow hκ hγ hc (hlip.gSmoothOn (gConvexOn_iff.mp hc) hX) x hB
  let A := zeta κmin R / (2 * s)
  let θ := 1 - prgdFraction κmin R s γ⁻¹
  induction n with
  | zero =>
    have hb := prgd_warm_start hU hLow hκ hX hs hsL hμ hFx.2 hFx.1 hrun.2.1 hq.1 (hrun.2.2 0 hn) le_rfl
    have hC₀ : 0 ≤ C 0 := div_nonneg (zeta_pos _ dist_nonneg).le (by positivity)
    have hCA : C 0 ≤ A := div_le_div_of_nonneg_right (zeta_mono _ dist_nonneg (htrial 0 hn)) (by positivity)
    refine ⟨hC₀, by simpa only [pow_zero, one_mul], ?_⟩
    have he : dist (u 0) q ^ 2 = dist x q ^ 2 := by rw [hrun.1]
    change _ ≤ zeta κmin (dist (u 0) (z 0)) / (2 * s) * dist x q ^ 2
    rwa [← he]
  | succ n ih =>
    have hn' := Nat.lt_of_succ_lt hn
    obtain ⟨hc₀, hcA, hcv⟩ := ih hn'
    let θn := 1 - prgdFraction κmin (dist (u (n + 1)) (z (n + 1))) s γ⁻¹
    have hθn : 0 ≤ θn := sub_nonneg.mpr (prgdFraction_mem hs.le hμ dist_nonneg).2
    have hθnθ : θn ≤ θ := prgd_factor_mono hs.le hγ.le dist_nonneg (htrial (n + 1) hn)
    have hθ : 0 ≤ θ := hθn.trans hθnθ
    have hstep := prgd_step_contract hU hLow hκ hX hs hsL hμ hFx.2 hFx.1 (hrun.2.mem hn.le) hq.1
      (hrun.2.2 (n + 1) hn) (R := dist (u (n + 1)) (z (n + 1))) le_rfl
    refine ⟨mul_nonneg hθn hc₀, ?_, ?_⟩
    · change θn * C n ≤ θ ^ (n + 1) * A
      rw [pow_succ', mul_assoc]
      exact mul_le_mul hθnθ hcA hc₀ hθ
    · change _ ≤ (θn * C n) * dist x q ^ 2
      rw [mul_assoc]
      exact hstep.trans (mul_le_mul_of_nonneg_left hcv hθn)

/-- Observing a coefficient at most `ε` certifies the relative proximal test. -/
theorem projected_prox_criterion {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hLow : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {h : M → ℝ} {gh : ∀ a, T a}
    {γ L D ε : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hc : GConvexOn X h gh) (hlip : GLipschitzGradOn X gh L) {x q : M}
    (hB : ∀ a ∈ X, dist a x ≤ D) (hq : IsProximalPoint X h γ x q)
    {n : ℕ} {u z : ℕ → M} (hrun : IsProjectedProxRun X gh κmin L D γ x (n + 1) u z)
    (hε : projectedProxCoefficient κmin (projectedProxStep κmin L D γ) γ u z n ≤ ε) :
    u (n + 1) ∈ X ∧ proxValue h γ x (u (n + 1)) ≤ proxValue h γ x q + ε * dist x q ^ 2 := by
  have hh := (projected_prox_relative hU hLow hκ hX hγ hL hD hc hlip hB hq hrun n (Nat.lt_succ_self _)).2.2
  exact ⟨hrun.2.mem le_rfl, (sub_le_iff_le_add.mp (hh.trans
    (mul_le_mul_of_nonneg_right hε (sq_nonneg _)))).trans_eq (add_comm _ _)⟩

/-- The uniform budget implies the observable test, with no bound on `d(x,q)` required. -/
theorem projected_prox_log_accuracy {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hLow : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {h : M → ℝ} {gh : ∀ a, T a}
    {γ L D G ε : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hD : 0 ≤ D) (hε : 0 < ε)
    (hc : GConvexOn X h gh) (hlip : GLipschitzGradOn X gh L) {x q : M} (hxG : ‖gh x‖ ≤ G)
    (hB : ∀ a ∈ X, dist a x ≤ D) (hq : IsProximalPoint X h γ x q)
    {n : ℕ} {u z : ℕ → M} (hrun : IsProjectedProxRun X gh κmin L D γ x (n + 1) u z)
    (hbudget : ProjectedProxLogBudget κmin L D γ G ε n) :
    IsCertifiedProjectedProxRun X gh κmin L D γ ε x n u z := by
  let s := projectedProxStep κmin L D γ
  let R₀ := s * (‖gh x‖ + L * D + D / γ)
  let R := s * (G + L * D + D / γ)
  let A := zeta κmin R / (2 * s)
  have hs : 0 < s := inv_pos.mpr (add_pos_of_nonneg_of_pos hL (div_pos (zeta_pos _ hD) hγ))
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; positivity
  have hRR : R₀ ≤ R := mul_le_mul_of_nonneg_left (add_le_add_left (add_le_add_left hxG _) _) hs.le
  have hR : 0 ≤ R := hR₀.trans hRR
  have hμ := inv_nonneg.mpr hγ.le
  have hθ : 0 ≤ 1 - prgdFraction κmin R₀ s γ⁻¹ := sub_nonneg.mpr (prgdFraction_mem hs.le hμ hR₀).2
  have hd := div_le_div_of_nonneg_right (zeta_mono κmin hR₀ hRR) (by positivity : 0 ≤ 2 * s)
  have he := pow_le_pow_left₀ hθ (prgd_factor_mono (κ := κmin) hs.le hγ.le hR₀ hRR) n
  have hrel := (projected_prox_relative hU hLow hκ hX hγ hL hD hc hlip hB hq hrun n (Nat.lt_succ_self _)).2.1
  have hA₀ : 0 ≤ zeta κmin R₀ / (2 * s) := div_nonneg (zeta_pos _ hR₀).le (by positivity)
  have hA : 0 ≤ A := div_nonneg (zeta_pos _ hR).le (by positivity)
  refine ⟨hrun, hrel.trans ((mul_le_mul he hd hA₀ (pow_nonneg (sub_nonneg.mpr (prgdFraction_mem hs.le hμ hR).2) _)).trans ?_)⟩
  have hpow := Lemmata.RiemannianMinMax.Proof.prgd_factor_pow_le_exp (κ := κmin) hs.le hμ hR n
  have hbound := mul_le_mul_of_nonneg_right hpow hA
  rw [neg_mul] at hbound
  refine hbound.trans ?_
  rw [mul_comm]
  exact Lemmata.RiemannianMinMax.Proof.mul_exp_neg_le_of_log_le hA hε hbudget

/-- The logarithmic budget has a finite witness. For the accuracy test it is used at
positive tolerance. -/
theorem projected_prox_budget_exists {κ L D γ G ε : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hG : 0 ≤ G) : ∃ n, ProjectedProxLogBudget κ L D γ G ε n := by
  let s := projectedProxStep κ L D γ
  let R := s * (G + L * D + D / γ)
  have hs : 0 < s := inv_pos.mpr (add_pos_of_nonneg_of_pos hL (div_pos (zeta_pos _ hD) hγ))
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hz := zeta_pos κ hR
  let θ := s * γ⁻¹ / zeta κ R
  have hθ : 0 < θ := by dsimp [θ]; positivity
  obtain ⟨n, hn⟩ := exists_nat_ge (Real.log (zeta κ R / (2 * s) / ε) / θ)
  refine ⟨n, ?_⟩
  change Real.log (zeta κ R / (2 * s) / ε) ≤ θ * (n : ℝ)
  exact ((div_le_iff₀ hθ).mp hn).trans_eq (mul_comm _ _)

/-- The two certified scalar solves supply a RIOD step at the selected precision. -/
theorem riod_projected_step {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hLow : CosineLower M κmax)
    (hκ : κmax ≤ 0) {X : Set M} (hX : GConvexSet X) {ℓ h : M → ℝ} {g gh : ∀ a, T a}
    {γ L D ε : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hℓc : GConvexOn X ℓ g) (hℓlip : GLipschitzGradOn X g L)
    (hhc : GConvexOn X h gh) (hhlip : GLipschitzGradOn X gh L) {x q p : M}
    (hB : ∀ a ∈ X, dist a x ≤ D) (hq : IsProximalPoint X h γ x q) (hp : IsProximalPoint X ℓ γ x p)
    {n m : ℕ} {u z u' z' : ℕ → M}
    (hh : IsCertifiedProjectedProxRun X gh κmin L D γ ε x n u z)
    (hℓ : IsCertifiedProjectedProxRun X g κmin L D γ ε x m u' z') :
    IsRIODStep X ℓ h γ ε x q p (u (n + 1)) (u' (m + 1)) := by
  obtain ⟨ha, ha'⟩ := projected_prox_criterion hU hLow hκ hX hγ hL hD hhc hhlip hB hq hh.1 hh.2
  obtain ⟨hb, hb'⟩ := projected_prox_criterion hU hLow hκ hX hγ hL hD hℓc hℓlip hB hp hℓ.1 hℓ.2
  exact ⟨hq, hp, ha, hb, ha', hb'⟩

private theorem riod_precision_anti {γ L κ D G H : ℝ} (hγ : 0 < γ) (hκ : κ ≤ 0)
    (hG : 0 ≤ G) (hGH : G ≤ H) (t : ℕ) :
    riodPrecision γ L κ D H t ≤ riodPrecision γ L κ D G t := by
  unfold riodPrecision
  have hpos : (0 : ℝ) < max 4 (((t : ℝ) + 2) ^ 2 *
      (15 + 8 * γ ^ 2 * L ^ 2 + 2 * γ ^ 2 * G ^ 2 * ((D ^ 2)⁻¹ + 48 * -κ))) :=
    lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hk := neg_nonneg.mpr hκ
  apply inv_anti₀ (by positivity)
  gcongr

/-- RIOD's observed hint precision is met by a finite budget using the starting gradient.
After accepting the hint, the loss solve uses the accepted precision as a fixed tolerance. -/
theorem riod_projected_stopping {κmin κmax : ℝ} (hU : CosineUpper M κmin) (hLow : CosineLower M κmax)
    (hκ : κmax ≤ 0) (hkmin : κmin ≤ 0) {X : Set M} (hX : GConvexSet X) {h : M → ℝ} {gh : ∀ a, T a}
    {γ L D : ℝ} (hγ : 0 < γ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hc : GConvexOn X h gh) (hlip : GLipschitzGradOn X gh L) {x q : M}
    (hB : ∀ a ∈ X, dist a x ≤ D) (hq : IsProximalPoint X h γ x q) (t : ℕ) : (
    let ε₀ := riodPrecision γ L κmin D (‖gh x‖ + L * D) t
    (∃ n, ProjectedProxLogBudget κmin L D γ ‖gh x‖ ε₀ n) ∧
      ∀ {n : ℕ} {u z : ℕ → M}, IsProjectedProxRun X gh κmin L D γ x (n + 1) u z →
        ProjectedProxLogBudget κmin L D γ ‖gh x‖ ε₀ n →
        IsCertifiedProjectedProxRun X gh κmin L D γ
          (riodPrecision γ L κmin D ‖gh (u (n + 1))‖ t) x n u z) := by
  intro ε₀
  refine ⟨projected_prox_budget_exists hγ hL hD (norm_nonneg _), ?_⟩
  intro n u z hrun hbudget
  have hr := projected_prox_log_accuracy hU hLow hκ hX hγ hL hD (riodPrecision_pos hγ t)
    hc hlip (le_refl ‖gh x‖) hB hq hrun hbudget
  have hx : x ∈ X := hrun.1 ▸ hrun.2.1
  have hy := hrun.2.mem (k := n + 1) le_rfl
  have hG := (norm_grad_le_of_lipschitz hlip hx hy).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (hB _ hy) hL) ‖gh x‖)
  rw [add_comm (L * D)] at hG
  exact ⟨hrun, hr.2.trans (riod_precision_anti hγ hkmin (norm_nonneg _) hG t)⟩

section MinMax

variable {N : Type*} [MetricSpace N] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]

/-- The projected subroutine alternative of Corollary 4, once the relative accuracy tests pass. -/
theorem rioda_projected_step {κmin κmax : ℝ} (hUM : CosineUpper M κmin) (hUN : CosineUpper N κmin)
    (hLM : CosineLower M κmax) (hLN : CosineLower N κmax) (hκ : κmax ≤ 0)
    {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {f : M → N → ℝ} {gx : ∀ x, N → T x} {gy : M → ∀ y, S y} {γ μ L D ε : ℝ}
    (hγ : 0 < γ) (hμ : 0 ≤ μ) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hf : StronglyConvexConcaveOn X Y f gx gy μ) (hlip : SaddleLipschitzOn X Y gx gy L)
    {x qx px : M} {y qy py : N} (hBX : ∀ v ∈ X, dist v x ≤ D) (hBY : ∀ w ∈ Y, dist w y ≤ D)
    {a b c d : ℕ} {ua za uc zc : ℕ → M} {ub zb ud zd : ℕ → N}
    (hrun : IsCertifiedProjectedRIODARound X Y gx gy κmin γ L D ε x y a b c d ua za uc zc ub zb ud zd)
    (hqx : IsProximalPoint X (fun v => f v y) γ x qx)
    (hqy : IsProximalPoint Y (fun w => -f x w) γ y qy)
    (hpx : IsProximalPoint X (fun v => f v (ub (b + 1))) γ x px)
    (hpy : IsProximalPoint Y (fun w => -f (ua (a + 1)) w) γ y py) :
    IsRIODAStep X Y f γ ε x y qx px qy py (ua (a + 1)) (ub (b + 1)) (uc (c + 1)) (ud (d + 1)) := by
  obtain ⟨ha, hb, hc, hd⟩ := hrun
  have hx : x ∈ X := ha.1.1 ▸ ha.1.2.1
  have hy : y ∈ Y := hb.1.1 ▸ hb.1.2.1
  have hA := ha.1.2.mem (k := a + 1) le_rfl
  have hB := hb.1.2.mem (k := b + 1) le_rfl
  exact ⟨riod_projected_step hUM hLM hκ hX hγ hL hD
      ((hf.1 _ hB).gConvexOn hμ) (hlip.1 _ hB) ((hf.1 _ hy).gConvexOn hμ) (hlip.1 _ hy) hBX hqx hpx ha hc,
    riod_projected_step hUN hLN hκ hY hγ hL hD
      ((hf.2 _ hA).gConvexOn hμ) (lipschitzGrad_neg (hlip.2.1 _ hA))
      ((hf.2 _ hx).gConvexOn hμ) (lipschitzGrad_neg (hlip.2.1 _ hx)) hBY hqy hpy hb hd⟩

private theorem rioda_precision_anti {L κ G H E Δ : ℝ} (hL : 0 < L) (hκ : κ ≤ 0) (hE : 0 < E)
    (hΔ : 0 < Δ) (hG : 0 ≤ G) (hGH : G ≤ H) : riodaPrecision L κ H E Δ ≤ riodaPrecision L κ G E Δ := by
  have hk := neg_nonneg.mpr hκ
  unfold riodaPrecision
  apply mul_le_mul_of_nonneg_left _ hL.le
  apply min_le_min_left
  apply inv_anti₀ (by positivity)
  gcongr

/-- The two observed hint coefficients of RIODA eventually pass its common precision test.
Only the initial pair of gradient norms and a feasible radius enter the sufficient budget. -/
theorem rioda_projected_stopping {κmin κmax : ℝ} (hUM : CosineUpper M κmin) (hUN : CosineUpper N κmin)
    (hLM : CosineLower M κmax) (hLN : CosineLower N κmax) (hκ : κmax ≤ 0) (hkmin : κmin ≤ 0)
    {X : Set M} {Y : Set N} (hX : GConvexSet X) (hY : GConvexSet Y)
    {f : M → N → ℝ} {gx : ∀ x, N → T x} {gy : M → ∀ y, S y} {L D E Δ μ : ℝ}
    (hL : 0 < L) (hD : 0 ≤ D) (hE : 0 < E) (hΔ : 0 < Δ) (hμ : 0 ≤ μ)
    (hf : StronglyConvexConcaveOn X Y f gx gy μ) (hlip : SaddleLipschitzOn X Y gx gy L)
    {x qx : M} {y qy : N} (hx : x ∈ X) (hy : y ∈ Y)
    (hBX : ∀ v ∈ X, dist v x ≤ D) (hBY : ∀ w ∈ Y, dist w y ≤ D)
    (hqx : IsProximalPoint X (fun v => f v y) (1 / (4 * L)) x qx)
    (hqy : IsProximalPoint Y (fun w => -f x w) (1 / (4 * L)) y qy) : (
    let γ := 1 / (4 * L)
    let H := max ‖gx x y‖ ‖gy x y‖
    let ε₀ := riodaPrecision L κmin (H + L * D) E Δ
    (∃ n, ProjectedProxLogBudget κmin L D γ H ε₀ n) ∧
      ∀ {n : ℕ} {u z : ℕ → M} {v w : ℕ → N},
        IsProjectedProxRun X (fun a => gx a y) κmin L D γ x (n + 1) u z →
        IsProjectedProxRun Y (fun b => -gy x b) κmin L D γ y (n + 1) v w →
        ProjectedProxLogBudget κmin L D γ H ε₀ n →
        let ε := riodaPrecision L κmin (max ‖gx (u (n + 1)) y‖ ‖gy x (v (n + 1))‖) E Δ
        IsCertifiedProjectedProxRun X (fun a => gx a y) κmin L D γ ε x n u z ∧
          IsCertifiedProjectedProxRun Y (fun b => -gy x b) κmin L D γ ε y n v w) := by
  intro γ H ε₀
  have hγ : 0 < γ := by dsimp [γ]; positivity
  have hH : 0 ≤ H := (norm_nonneg _).trans (le_max_left _ _)
  have hk := neg_nonneg.mpr hkmin
  have hε₀ : 0 < ε₀ := by dsimp [ε₀, riodaPrecision]; positivity
  refine ⟨projected_prox_budget_exists hγ hL.le hD hH, ?_⟩
  intro n u z v w hrunX hrunY hn ε
  have hA := hrunX.2.mem (k := n + 1) le_rfl
  have hB := hrunY.2.mem (k := n + 1) le_rfl
  have hxG : ‖gx x y‖ ≤ H := le_max_left _ _
  have hyG : ‖gy x y‖ ≤ H := le_max_right _ _
  have hxG' := (norm_grad_le_of_lipschitz (hlip.1 y hy) hx hA).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hBX _ hA) hL.le) hxG)
  have hyG' := (norm_grad_le_of_lipschitz (hlip.2.1 x hx) hy hB).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hBY _ hB) hL.le) hyG)
  have hG := max_le hxG' hyG'
  rw [add_comm (L * D)] at hG
  have he : ε₀ ≤ ε := rioda_precision_anti hL hkmin hE hΔ ((norm_nonneg _).trans (le_max_left _ _)) hG
  have hcertX := projected_prox_log_accuracy hUM hLM hκ hX hγ hL.le hD hε₀
    ((hf.1 y hy).gConvexOn hμ) (hlip.1 y hy) hxG hBX hqx hrunX hn
  have hcertY := projected_prox_log_accuracy hUN hLN hκ hY hγ hL.le hD hε₀
    ((hf.2 x hx).gConvexOn hμ) (lipschitzGrad_neg (hlip.2.1 x hx))
    (by simpa only [norm_neg] using hyG) hBY hqy hrunY hn
  exact ⟨⟨hrunX, hcertX.2.trans he⟩, ⟨hrunY, hcertY.2.trans he⟩⟩

end MinMax
end Lemmata.RiemannianOptimism
