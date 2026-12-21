module

public import Lemmata.RLModelMismatch.Proof.GradientFit

@[expose] public section

namespace Lemmata.RLModelMismatch.NonlinearGTD
open Lemmata.RL Filter MeasureTheory
open scoped RealInnerProductSpace Topology
noncomputable section

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype J]
  {C : Set H} {p : J → ℝ} {s : H → J → Observation H} {fit : H → H} {L m : ℝ} {Γ : H → H}

/-- The equilibrium condition uses the fitted drift. It says nothing about stability. -/
def stationary (C : Set H) (p : J → ℝ) (s : H → J → Observation H) (fit : H → H) :=
  {x ∈ C | ∀ y ∈ C, ⟪field p s fit x,y-x⟫ ≤ 0}

namespace Regular

def problem (h : Regular C p s L m) (hp : IsProbabilityRow p) (hf : Fitted C p s fit)
    (hne : C.Nonempty) (hC : IsCompact C) (hcv : Convex ℝ C) (hΓ : NearestMap C Γ) : ProjectedLoss H where
  C := C
  ne := hne
  compact := hC
  convex := hcv
  Γ := Γ
  nearest := hΓ
  J := objective p s fit
  nonneg := fun x hx => (mul_nonneg h.pos.le (sq_nonneg _)).trans (h.gram _ hx _)
  continuous := continuous_of_model (fun _ hx _ hy => h.model hp hf hx hy)
  field := field p s fit
  L := curvature L m
  pos := by have hm := h.pos; unfold curvature; positivity
  model := fun _ hx _ hy => h.model hp hf hx hy

/-- Convexity upgrades stationarity to minimization; no stability condition is needed. -/
theorem convex_case (h : Regular C p s L m) (hp : IsProbabilityRow p) (hf : Fitted C p s fit)
    (hne : C.Nonempty) (hC : IsCompact C) (hΓ : NearestMap C Γ)
    (hcv : ConvexOn ℝ C (objective p s fit)) (x : H) :
    x ∈ stationary C p s fit ↔ x ∈ C ∧ IsMinOn (objective p s fit) C x :=
  (h.problem hp hf hne hC hcv.1 hΓ).stationary_iff_min hcv x

lemma tracking (h : Regular C p s L m) (hp : IsProbabilityRow p) (hf : Fitted C p s fit)
    (hne : C.Nonempty) (hC : IsCompact C) (hcv : Convex ℝ C) (hΓ : NearestMap C Γ) (tdc : Bool) :
    ∃ B, Tracking (h.problem hp hf hne hC hcv hΓ) p fit (G s tdc) (Y s) B m := by
  have hm := h.pos
  let B := max (L^2/m) (max (fitLip L m) (L^2))
  have hb : L^2 ≤ B := le_max_of_le_right (le_max_right ..)
  refine ⟨B,(sq_nonneg _).trans hb,hm,fun x hx => (h.fitted_bound hp hf hx).trans (le_max_left ..),
    fun x hx y hy => (h.fit_lip hp hf hy hx).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_left ..)) (norm_nonneg _)),fun x hx j => ?_,
    fun x hx => h.radial hf hx _,fun R hR => ?_⟩
  · exact ((h.bounded _ hx j).growth _).trans (mul_le_mul_of_nonneg_right hb (by positivity))
  let U := max R (L^2/m)
  have hu : 0 ≤ U := hR.trans (le_max_left ..)
  let A := L^2*(3+2*U)
  have ha : 0 ≤ A := by unfold A; positivity
  refine ⟨max (A*U+L^2) A,ha.trans (le_max_right ..),fun x hx hw => ?_⟩
  have hw' : ‖x.2‖ ≤ U := hw.trans (le_max_left ..)
  have hz : ‖fit x.1‖ ≤ U := (h.fitted_bound hp hf hx).trans (le_max_right ..)
  refine ⟨fun j => (Observation.slow_bound (h.bounded _ hx j) tdc hw').trans (le_max_left ..),?_⟩
  change ‖(∑ j, p j • (s x.1 j).slow tdc x.2) - field p s fit x.1‖ ≤ _
  rw [← hf.slow tdc hx,← Finset.sum_sub_distrib]
  simp only [← smul_sub]
  exact norm_mean_le hp _ fun j => (Observation.slow_lip (h.bounded _ hx j) tdc hw' hz).trans
    (mul_le_mul_of_nonneg_right (le_max_right ..) (norm_nonneg _))

end Regular

variable {Ω : Type*}

/-- The actual projected nonlinear GTD2 (`false`) or TDC (`true`) recursion. No fit
or projection of the fast weight is computed by this update. -/
def run (Γ : H → H) (s : H → J → Observation H) (tdc : Bool) (a b : ℕ → ℝ)
    (θ₀ w₀ : H) (X : ℕ → Ω → J) : ℕ → Ω → H × H
  | 0, _ => (θ₀,w₀)
  | n+1, ω =>
    let x := run Γ s tdc a b θ₀ w₀ X n ω
    (Γ (x.1 + a n • (s x.1 (X n ω)).slow tdc x.2),x.2 + b n • (s x.1 (X n ω)).fast x.2)

variable [MeasurableSpace J] [MeasurableSingletonClass J] [mΩ : MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → J} {a b : ℕ → ℝ}

/-- Projected nonlinear GTD2 and TDC track the moving fast fit and approach the
stationary set. With finite stationary set both parameters have limits. -/
theorem Regular.limit (h : Regular C p s L m) (hp : IsProbabilityRow p) (hf : Fitted C p s fit)
    (hC : IsCompact C) (hcv : Convex ℝ C) (hΓ : NearestMap C Γ)
    (hs : RowSampling μ ℱ (fun _ : Unit => p) (fun n ω _ => X n ω)) (hab : TwoScales a b)
    (hc : Summable fun n => a n^2/b n) (tdc : Bool) {θ₀ : H} (hθ : θ₀ ∈ C) (w₀ : H) : (
    let q := run Γ s tdc a b θ₀ w₀ X
    ∀ᵐ ω ∂μ, Tendsto (fun n => (q n ω).2-fit (q n ω).1) atTop (𝓝 0) ∧
      Summable (fun n => b n * ‖(q n ω).2-fit (q n ω).1‖^2) ∧
      (∀ ε > 0, ∀ᶠ n in atTop, ∃ z ∈ stationary C p s fit, ‖(q n ω).1-z‖ < ε) ∧
      ((stationary C p s fit).Finite → ∃ z ∈ stationary C p s fit,
        Tendsto (fun n => (q n ω).1) atTop (𝓝 z) ∧ Tendsto (fun n => (q n ω).2) atTop (𝓝 (fit z)))) := by
  intro q
  let P := h.problem hp hf ⟨θ₀,hθ⟩ hC hcv hΓ
  obtain ⟨B,ht⟩ := h.tracking hp hf ⟨θ₀,hθ⟩ hC hcv hΓ tdc
  have hq : SampleRun X q (projectedPairStep P (G s tdc) (Y s) a b) := ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  have hi : ∀ ω, (q 0 ω).1 ∈ P.C := fun _ => hθ
  have hh := ht.limit hp hs hab hc hq hi
  by_cases hfin : (stationary C p s fit).Finite
  · filter_upwards [hh,ht.point_limit hp hs hab hc hq hi hfin] with ω hw hw'
    exact ⟨hw.1,hw.2.1,hw.2.2,fun _ => hw'⟩
  · filter_upwards [hh] with ω hw
    exact ⟨hw.1,hw.2.1,hw.2.2,fun hf' => (hfin hf').elim⟩

end
end Lemmata.RLModelMismatch.NonlinearGTD
