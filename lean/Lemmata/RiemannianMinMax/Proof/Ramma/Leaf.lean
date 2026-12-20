module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Drive

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

noncomputable section InnerDescent

/-- The lower modulus can be negative before primal regularization. The other
bounds may be enlarged to be strictly positive. -/
structure Scale where
  μ : ℝ
  L : ℝ
  G : ℝ
  smooth : 0 < L
  bound : 0 < G

/-- Scalar data for the projected descent solving a proximal problem. -/
structure Plan where
  γ : ℝ
  s : ℝ
  R : ℝ
  Z : ℝ

/-- One step for warm-up, then enough steps for the required exponential decrease. -/
def Plan.steps (P : Plan) (ratio : ℝ) : ℕ :=
  ⌈Real.log ratio / (P.s * P.γ⁻¹ / P.Z)⌉₊ + 1

def Plan.absSteps (P : Plan) (D τ : ℝ) := P.steps (P.Z / (2*P.s) * D^2 / τ)

def Plan.relSteps (P : Plan) (k : ℕ) := P.steps (P.Z / (2*P.s) / (riemaconDelta k / (78*P.γ)))

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T] {D ξ : ℝ}

variable (A : Domain M D ξ) (b : Scale)

def plan : Plan :=
  let γ := b.L⁻¹
  let s := (b.L + zeta A.κ (2*D)/γ)⁻¹
  let R := s*(b.G+2*D/γ)
  ⟨γ,s,R,zeta A.κ R⟩

/-- The region of the upper comparison is controlled by the trial, not
by the displacement after projection. -/
theorem plan_pos : 0 < (plan A b).s ∧ 0 ≤ (plan A b).R ∧ 0 < (plan A b).Z := by
  have hD := A.nonneg
  have hG := b.bound
  have hL := b.smooth
  have hz := zeta_pos A.κ (show 0 ≤ 2*D by positivity)
  have hs : 0 < (plan A b).s := by unfold plan; dsimp; positivity
  have hR : 0 ≤ (plan A b).R := mul_nonneg hs.le (by positivity)
  exact ⟨hs,hR,zeta_pos A.κ hR⟩

theorem plan_budget (r : ℝ) :
    Real.log r ≤ ((plan A b).s * (plan A b).γ⁻¹ / (plan A b).Z) *
      (⌈Real.log r / ((plan A b).s * (plan A b).γ⁻¹ / (plan A b).Z)⌉₊ : ℝ) := by
  obtain ⟨hs,_,hz⟩ := plan_pos A b
  have hγ : 0 < (plan A b).γ := inv_pos.mpr b.smooth
  rw [mul_comm,← div_le_iff₀ (by positivity)]
  exact Nat.le_ceil _

/-- A slice is minimized; for the second variable take the negative payoff. -/
structure Slice (f : M → ℝ) (g : ∀ x, T x) : Prop where
  cont : ContinuousOn f A.X
  strong : StronglyGConvexOn A.X f g b.μ
  smooth : GSmoothOn A.X f g b.L
  bound : ∀ x ∈ A.X, ‖g x‖ ≤ b.G

def descent [HasExpMap M T] (A : Domain M D ξ) (b : Scale) (g : ∀ x, T x) (c u : M) (n : ℕ) : Paid M :=
  let P := plan A b
  repeatCall (fun a => (A.proj (expMap a (-(P.s • proximalGrad g P.γ c a))), 2)) u n

variable {A b} {f : M → ℝ} {g : ∀ x, T x}

/-- Projected descent uses one partial gradient and one metric projection
per step. The extra log vector of the penalty is computed geometrically. -/
theorem descent_spec [HasExpMap M T] {A : Domain M D ξ} (g : ∀ x, T x) (b : Scale) (c : M)
    {u : M} (hu : u ∈ A.X) (n : ℕ) : (
    let P := plan A b
    let r := descent A b g c u
    let y := fun k => (r k).1
    let z := fun k => expMap (y k) (-(P.s • proximalGrad g P.γ c (y k)))
    (r n).2 = n*2 ∧ IsPRGDRun A.X (proximalGrad g P.γ c) P.s n y z) := by
  intro P r y z
  have hstep (k : ℕ) : y (k+1) = A.proj (z k) := rfl
  refine ⟨?_, hu, fun k _ => ⟨logMap_expMap _ _, hstep k ▸ A.project _⟩⟩
  induction n with
  | zero => rfl
  | succ k ih =>
    change (r k).2 + 2 = _
    rw [ih, Nat.succ_mul]

theorem Slice.prox (h : Slice A b f g) (γ : ℝ) (c : M) : ∃ q, IsProximalPoint A.X f γ c q := by
  obtain ⟨q,hq,hm⟩ := A.comp.exists_isMinOn ⟨_,(A.project c).1⟩
    (h.cont.add (by fun_prop) : ContinuousOn (proxValue f γ c) A.X)
  exact ⟨q,hq,fun _ ha => hm ha⟩

theorem Slice.absolute [HasExpMap M T] (h : Slice A b f g) (hμ : 0 < b.μ) {u c : M}
    (hu : u ∈ A.X) (hc : A.Near c) {τ : ℝ} (hτ : 0 < τ) : (
    let P := plan A b
    let n := P.absSteps D τ
    let r := descent A b g c u n
    r.2 = n*2 ∧ ∃ q, IsAbsoluteProx A.X f b.L⁻¹ τ c q r.1) := by
  intro P n r
  obtain ⟨q,hq⟩ := h.prox b.L⁻¹ c
  obtain ⟨hcost,hrun⟩ := descent_spec g b c hu n
  have hD := A.nonneg
  exact ⟨hcost,q, Proof.prgd_absolute_prox_aux A.geom.1 A.geom.2.1 le_rfl A.cvx (inv_pos.mpr b.smooth)
    b.smooth.le (by positivity : 0 ≤ 2*D) b.bound.le hτ (h.strong.gConvexOn hμ.le) h.smooth
    A.diam h.bound hq hc _ hrun (plan_budget A b (P.Z / (2*P.s) * D^2 / τ))⟩

/-- The smooth response solver, using the same feasible start for the projected
subproblems. No minimizer, function value or tolerance oracle is queried. -/
def response [HasExpMap M T] (A : Domain M D ξ) (b : Scale) (g : ∀ x, T x) (u : M) (ε : ℝ) : Paid M :=
  let n := (plan A b).absSteps D (tolerance b.L⁻¹ b.μ ξ ε)
  accelerate D ξ b.L⁻¹ b.μ ε (fun c => descent A b g c u n) u

def responseCost (A : Domain M D ξ) (b : Scale) (ε : ℝ) : ℕ :=
  (rounds b.L⁻¹ b.μ ξ D ε + 1) * ((plan A b).absSteps D (tolerance b.L⁻¹ b.μ ξ ε) * 2)

theorem response_spec [HasExpMap M T] {A : Domain M D ξ} {b : Scale} {f : M → ℝ} {g : ∀ x, T x}
    (h : Slice A b f g) (hμ : 0 < b.μ) {u : M} (hu : u ∈ A.X) {ε : ℝ} (hε : 0 < ε) : (
    let r := response A b g u ε
    r.1 ∈ A.X ∧ (∀ p ∈ A.X, f r.1 - f p ≤ ε) ∧ r.2 = responseCost A b ε) := by
  have hγ := inv_pos.mpr b.smooth
  have ht := tolerance_pos hγ hμ A.one hε
  let n := (plan A b).absSteps D (tolerance b.L⁻¹ b.μ ξ ε)
  exact accelerate_spec A hγ hμ hε (h.strong.stronglyGeodesicallyConvexOn A.cvx) hu
    (call := fun c => descent A b g c u n) (C := n*2) (fun _ hc => h.absolute hμ hu hc ht)

/-- For relative accuracy project the center itself, charging one extra query. -/
def relativeCall [HasExpMap M T] (A : Domain M D ξ) (b : Scale) (g : ∀ x, T x) (m k : ℕ) (c : M) : Paid M :=
  let r := descent A b g c (A.proj c) ((plan A b).relSteps (max m k))
  (r.1, 1 + r.2)

theorem Slice.relative [HasExpMap M T] (h : Slice A b f g) (hμ : 0 < b.μ) {c : M} (hc : A.Near c) (m k : ℕ) : (
    let r := relativeCall A b g m k c
    r.2 = 1 + (plan A b).relSteps (max m k)*2 ∧
      ∃ q, IsRiemaconProx A.X f b.L⁻¹ (riemaconDelta k) c q r.1) := by
  let P := plan A b
  let n := P.relSteps (max m k)
  let γ := b.L⁻¹
  have hγ : 0 < γ := inv_pos.mpr b.smooth
  obtain ⟨q,hq⟩ := h.prox γ c
  obtain ⟨hcost,hrun⟩ := descent_spec g b c (A.project c).1 n
  have hD := A.nonneg
  obtain ⟨hs,hR,_⟩ := plan_pos A b
  have hr (j : ℕ) (hj : j < n) :
      dist (descent A b g c (A.proj c) j).1
        (expMap _ (-(P.s • proximalGrad g γ c (descent A b g c (A.proj c) j).1))) ≤ P.R := by
    have hu := hrun.mem hj.le
    apply ((hrun.2 j hj).trial_dist hs.le).le.trans
    apply mul_le_mul_of_nonneg_left _ hs.le
    let a := (descent A b g c (A.proj c) j).1
    have ht := norm_sub_le (g a) (γ⁻¹ • logMap a c)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hγ.le),norm_logMap] at ht
    have hh := add_le_add (h.bound a hu) (mul_le_mul_of_nonneg_left (hc a hu) (inv_nonneg.mpr hγ.le))
    change ‖proximalGrad g γ c a‖ ≤ b.G + 2*D/γ
    simpa [proximalGrad, div_eq_mul_inv, mul_comm] using ht.trans hh
  have htest := prgd_relative_riemacon_prox A.geom.1 A.geom.2.1 le_rfl A.cvx hγ b.smooth.le
    (by positivity : 0 ≤ 2*D) hR (riemaconDelta_pos (max m k)) (h.strong.gConvexOn hμ.le)
    h.smooth hc hq _ (A.project c) hrun hr
    (plan_budget A b (P.Z / (2*P.s) / (riemaconDelta (max m k) / (78*P.γ))))
  refine ⟨congrArg (1 + ·) hcost,q,hq,htest.2.1,htest.2.2.trans ?_⟩
  have hd : riemaconDelta (max m k) ≤ riemaconDelta k := by
    unfold riemaconDelta
    gcongr
    exact le_max_right ..
  exact add_le_add_right (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd
    (sq_nonneg _)) (show 0 ≤ 78*γ by positivity)) _

end InnerDescent
end Lemmata.RiemannianMinMax.Ramma
