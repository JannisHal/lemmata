module

public import Lemmata.RiemannianMinMax.Proof.Ramma.WeakRun
public import Lemmata.RiemannianMinMax.Proof.WeakMoreau

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian Lemmata.RiemannianGD Lemmata.RiemannianAcceleration Filter Topology
open scoped RealInnerProductSpace

noncomputable section FirstOrder

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {D ξ : ℝ}

/-- First-order expansion in logarithmic coordinates, testing all nearby
points of the ambient geodesic space, not just feasible perturbations. -/
def LogGradient (f : M → ℝ) (x : M) (g : T x) : Prop :=
  Tendsto (fun y => (f y - f x - ⟪g,logMap x y⟫) / dist x y) (𝓝 x) (𝓝 0)

/-- The available exponential rays determine this first-order vector uniquely. -/
theorem LogGradient.unique [HasExpMap M T] {f : M → ℝ} {x : M} {g h : T x}
    (hg : LogGradient f x g) (hh : LogGradient f x h) : g = h := by
  by_contra hn
  let w := g-h
  have hw : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  let y (t : ℝ) := expMap x (t • w)
  have he (t : ℝ) : dist x (y t) = |t| * ‖w‖ := by
    rw [← norm_logMap,show logMap x (y t) = t • w from logMap_expMap _ _,norm_smul,Real.norm_eq_abs]
  have hy : Tendsto y (𝓝[>] (0:ℝ)) (𝓝 x) := by
    rw [tendsto_iff_dist_tendsto_zero]
    simp_rw [dist_comm _ x,he]
    have hc : Continuous (fun t : ℝ => |t| * ‖w‖) := by fun_prop
    simpa using hc.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0) |>.tendsto
  have ht := (hh.sub hg).comp hy
  have hv : Tendsto (fun _ : ℝ => ‖w‖) (𝓝[>] (0:ℝ)) (𝓝 (0-0:ℝ)) := by
    apply ht.congr'
    filter_upwards [self_mem_nhdsWithin] with t (hp : 0 < t)
    simp only [Function.comp_apply,he,abs_of_pos hp,← sub_div]
    rw [show logMap x (y t) = t • w from logMap_expMap _ _,sub_sub_sub_cancel_left,
      ← inner_sub_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    change t * ‖w‖^2 / (t*‖w‖) = ‖w‖
    field_simp
  have hz := tendsto_nhds_unique hv tendsto_const_nhds
  linarith only [hz,hw]

/-- Compactness supplies a comparison minimizer even at an exterior center. -/
theorem lower_prox {A : Domain M D ξ} {f : M → ℝ} (hl : LowerSemicontinuousOn f A.X)
    (hne : A.X.Nonempty) (γ : ℝ) (y : M) : ∃ q, IsProximalPoint A.X f γ y q := by
  have hcont : ContinuousOn (fun a => dist a y^2/(2*γ)) A.X := by fun_prop
  have hsc : LowerSemicontinuousOn (proxValue f γ y) A.X := hl.add hcont.lowerSemicontinuousOn
  obtain ⟨q,hq,hmin⟩ := hsc.exists_isMinOn hne A.comp
  exact ⟨q,hq,fun _ ha => hmin ha⟩

/-- The proximal log vector gives a first-order expansion of the constrained Moreau
envelope, including at the boundary. The envelope's argument is unrestricted. -/
theorem log_gradient {A : Domain M D ξ} {f : M → ℝ} {γ ρ : ℝ} (hγ : 0 < γ) (hν : 0 < γ⁻¹-ρ)
    (hf : StronglyGeodesicallyConvexOn A.X f (-ρ)) (hl : LowerSemicontinuousOn f A.X)
    {x p : M} (hx : x ∈ A.X) (hp : IsProximalPoint A.X f γ x p) :
    LogGradient (moreauEnvelope A.X f γ) x (-(γ⁻¹ • logMap x p)) := by
  let B := D+1
  let m := moreauEnvelope A.X f γ
  let r (y : M) := m y - m x - ⟪-(γ⁻¹ • logMap x p),logMap x y⟫
  let l (y : M) := -(Real.sqrt (2*B*dist x y/(γ*(γ⁻¹-ρ))) / γ)
  let u (y : M) := zeta A.κ B / (2*γ) * dist x y
  have hlim : Tendsto l (𝓝 x) (𝓝 0) := by
    have hc : Continuous l := by unfold l; fun_prop
    simpa [l] using hc.tendsto x
  have ulim : Tendsto u (𝓝 x) (𝓝 0) := by
    have hc : Continuous u := by unfold u; fun_prop
    simpa [u] using hc.tendsto x
  have h : ∀ᶠ y in 𝓝 x, l y ≤ r y / dist x y ∧ r y / dist x y ≤ u y := by
    filter_upwards [Metric.ball_mem_nhds x (by norm_num : (0:ℝ) < 1)] with y hy
    by_cases hxy : x = y
    · subst y; simp [u,l]
    have ht := dist_pos.mpr hxy
    obtain ⟨q,hq'⟩ := lower_prox (A := A) hl ⟨_,hx⟩ γ y
    have hq := hq'.1
    have bx (a : M) (ha : a ∈ A.X) : dist a x ≤ B := (A.diam a ha x hx).trans (by unfold B; linarith)
    have by' (a : M) (ha : a ∈ A.X) : dist a y ≤ B := (dist_triangle a x y).trans
      (add_le_add (A.diam _ ha _ hx) (by rw [dist_comm]; exact (Metric.mem_ball.mp hy).le))
    obtain ⟨h₁,h₂⟩ := weak_moreau_remainder A.geom.1 A.geom.2.1 le_rfl A.cvx hγ hν hf hp hq'
      (bx p hp.1) (by' p hp.1) (bx q hq) (by' q hq)
    rw [le_div_iff₀ ht,div_le_iff₀ ht]
    constructor
    · exact le_trans (le_of_eq (by unfold l; ring)) h₁
    · exact le_trans h₂ (le_of_eq (by unfold u; ring))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim ulim (h.mono fun _ => And.left)
    (h.mono fun _ => And.right)

variable {N : Type*} [MetricSpace N] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S]

theorem Regular.lower {A : Domain M D ξ} {B : Domain N D ξ} {F : Game T S}
    (h : Regular A B F) (hy : B.X.Nonempty) : LowerSemicontinuousOn (upperValue B.X F.f) A.X := by
  intro x hx a ha
  obtain ⟨y,hb⟩ := h.maxResp hx hy
  rw [hb.upperValue_eq] at ha
  filter_upwards [(h.x y hb.1).cont.lowerSemicontinuousOn x hx a ha,self_mem_nhdsWithin] with z hz hz'
  exact lt_of_lt_of_le hz (le_upperValue (h.upper _ hz') hb.1)

end FirstOrder
end Lemmata.RiemannianMinMax.Ramma
