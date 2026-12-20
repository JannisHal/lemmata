module

public import Lemmata.RLModelMismatch.Proof.GradientSample

@[expose] public section

namespace Lemmata.RLModelMismatch.NonlinearGTD
open Lemmata.RL Filter
open scoped RealInnerProductSpace Topology
noncomputable section

variable {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype J]

def Y (s : H → J → Observation H) (x : H × H) (j : J) := (s x.1 j).fast x.2

def G (s : H → J → Observation H) (tdc : Bool) (x : H × H) (j : J) := (s x.1 j).slow tdc x.2

def drift (p : J → ℝ) (s : H → J → Observation H) (θ w : H) := ∑ j, p j • (s θ j).fast w

def quadratic (p : J → ℝ) (s : H → J → Observation H) (θ w : H) :=
  ∑ j, p j * ⟪(s θ j).φ,w⟫^2

def objective (p : J → ℝ) (s : H → J → Observation H) (fit : H → H) (θ : H) := quadratic p s θ (fit θ)

def field (p : J → ℝ) (s : H → J → Observation H) (fit : H → H) (θ : H) :=
  ∑ j, p j • (s θ j).slow false (fit θ)

/-- The assumptions concern only observed coefficients on the constraint set. -/
structure Regular (C : Set H) (p : J → ℝ) (s : H → J → Observation H) (L m : ℝ) : Prop where
  bound : 0 ≤ L
  pos : 0 < m
  bounded : ∀ x ∈ C, ∀ j, (s x j).Bounded L
  taylor : ∀ x ∈ C, ∀ y ∈ C, ∀ j, (s x j).Taylor (s y j) (y-x) L
  gram : ∀ x ∈ C, ∀ w, m * ‖w‖^2 ≤ quadratic p s x w

def Fitted (C : Set H) (p : J → ℝ) (s : H → J → Observation H) (fit : H → H) : Prop :=
  ∀ x ∈ C, drift p s x (fit x) = 0

variable {C : Set H} {p : J → ℝ} {s : H → J → Observation H} {fit : H → H} {L m : ℝ}

lemma Fitted.slow (hf : Fitted C p s fit) (tdc : Bool) {x : H} (hx : x ∈ C) :
    ∑ j, p j • (s x j).slow tdc (fit x) = field p s fit x := by
  cases tdc
  · rfl
  · simp only [Observation.tdc_step,smul_add,Finset.sum_add_distrib]
    exact (congrArg (field p s fit x + ·) (hf x hx)).trans (add_zero _)

/-- Completing the square at the fast fit identifies the optimized score and the
exact cost of freezing a previous weight. -/
theorem Fitted.square (hf : Fitted C p s fit) {x : H} (hx : x ∈ C) (w : H) :
    objective p s fit x = (∑ j, p j * (s x j).score w) + quadratic p s x (w-fit x) := by
  have hz : ⟪drift p s x (fit x),w⟫ = 0 := by rw [hf _ hx,inner_zero_left]
  -- The cross term is twice the pairing with the mean fast update.
  rw [show objective p s fit x = objective p s fit x + 2*⟪drift p s x (fit x),w⟫ by rw [hz]; ring]
  simp only [objective,quadratic,drift,Observation.score,Observation.fast,Observation.residual,
    sum_inner,real_inner_smul_left,inner_sub_right,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intros; ring

namespace Regular

lemma radial (h : Regular C p s L m) (hf : Fitted C p s fit) {x : H} (hx : x ∈ C) (w : H) :
    ⟪w-fit x,drift p s x w⟫ ≤ -m*‖w-fit x‖^2 := by
  rw [← sub_zero (drift p s x w),← hf x hx, neg_mul]
  apply le_trans _ (neg_le_neg (h.gram _ hx (w-fit x)))
  simp only [drift,quadratic,Observation.fast,Observation.residual,inner_sub_right,inner_sum,
    real_inner_smul_right,real_inner_comm (w-fit x),← Finset.sum_sub_distrib]
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_le_sum; intro j _
  simp only [inner_sub_left,real_inner_comm w,real_inner_comm (fit x)]
  exact le_of_eq (by ring)

lemma distance (h : Regular C p s L m) (hf : Fitted C p s fit) {x : H} (hx : x ∈ C) (w : H) :
    ‖w-fit x‖ ≤ ‖drift p s x w‖ / m := by
  have hm := h.pos
  by_cases hw : w = fit x
  · rw [hw,sub_self,norm_zero]; positivity
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr (sub_ne_zero.mpr hw))
  rw [← mul_div_assoc,le_div_iff₀ hm]
  linarith only [h.radial hf hx w,(neg_le_abs _).trans (abs_real_inner_le_norm (w-fit x) (drift p s x w))]

lemma fitted_bound (h : Regular C p s L m) (hp : IsProbabilityRow p) (hf : Fitted C p s fit)
    {x : H} (hx : x ∈ C) : ‖fit x‖ ≤ L^2/m := by
  have he := h.distance hf hx 0
  rw [zero_sub,norm_neg] at he
  apply he.trans
  apply div_le_div_of_nonneg_right _ h.pos.le
  exact norm_mean_le hp _ fun j => by simpa using (h.bounded x hx j).growth 0

lemma drift_lip (h : Regular C p s L m) (hp : IsProbabilityRow p) {x y : H} (hx : x ∈ C) (hy : y ∈ C)
    (w : H) : ‖drift p s y w - drift p s x w‖ ≤ 2*L^2*(1+‖w‖)*‖y-x‖ := by
  simp only [drift,← Finset.sum_sub_distrib,← smul_sub]
  exact norm_mean_le hp _ fun j => Observation.fast_lip (h.bounded _ hx j) (h.bounded _ hy j)
    (h.taylor _ hx _ hy j) w

def fitLip (L m : ℝ) := 2*L^2*(1+L^2/m)/m

/-- Uniform Gram coercivity turns coefficient bounds into a Lipschitz moving fit. -/
theorem fit_lip (h : Regular C p s L m) (hp : IsProbabilityRow p) (hf : Fitted C p s fit)
    {x y : H} (hx : x ∈ C) (hy : y ∈ C) : ‖fit y-fit x‖ ≤ fitLip L m * ‖y-x‖ := by
  have he := h.drift_lip hp hx hy (fit y)
  rw [hf y hy,zero_sub,norm_neg] at he
  apply (h.distance hf hx _).trans
  rw [fitLip,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (he.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl (h.fitted_bound hp hf hy)) (by positivity))
      (norm_nonneg _))) h.pos.le

lemma quad_upper (h : Regular C p s L m) (hp : IsProbabilityRow p) {x : H} (hx : x ∈ C) (w : H) :
    quadratic p s x w ≤ (L*‖w‖)^2 := by
  have he : ∀ j, |⟪(s x j).φ,w⟫^2| ≤ (L*‖w‖)^2 := by
    intro j
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right (h.bounded _ hx j).φ (norm_nonneg _))) 2
  exact (le_abs_self _).trans (norm_mean_le hp (fun j => ⟪(s x j).φ,w⟫^2) he)

def curvature (L m : ℝ) := L^2*(6*(L^2/m)+3*(L^2/m)^2) + (L*fitLip L m)^2

/-- The true moment objective has a quadratic model with negative half-gradient equal
to the fitted slow drift. This does not require differentiating the inverse Gram matrix. -/
theorem model (h : Regular C p s L m) (hp : IsProbabilityRow p) (hf : Fitted C p s fit)
    {x y : H} (hx : x ∈ C) (hy : y ∈ C) :
    |objective p s fit y-objective p s fit x + 2*⟪field p s fit x,y-x⟫| ≤ curvature L m * ‖y-x‖^2 := by
  let w := fit x
  let f := fun j => (s y j).score w - (s x j).score w + 2*⟪(s x j).slow false w,y-x⟫
  have he : objective p s fit y-objective p s fit x + 2*⟪field p s fit x,y-x⟫ =
      (∑ j, p j • f j) + quadratic p s y (fit x-fit y) := by
    rw [hf.square hy (fit x),hf.square hx (fit x),sub_self]
    simp only [field,f,w,quadratic,inner_zero_right,zero_pow (by decide : 2 ≠ 0),mul_zero,
      Finset.sum_const_zero,add_zero,sum_inner,real_inner_smul_left,smul_eq_mul,mul_add,mul_sub,
      Finset.sum_add_distrib,Finset.sum_sub_distrib,mul_left_comm (p _) 2,← Finset.mul_sum]
    ring
  have hm : |∑ j, p j • f j| ≤ L^2*(6*(L^2/m)+3*(L^2/m)^2)*‖y-x‖^2 :=
    norm_mean_le hp f fun j => Observation.score_model (h.bounded _ hx j) (h.taylor _ hx _ hy j)
      (h.fitted_bound hp hf hx)
  rw [he,curvature,add_mul]
  apply (abs_add_le ..).trans
  apply add_le_add hm
  rw [abs_of_nonneg ((mul_nonneg h.pos.le (sq_nonneg _)).trans (h.gram _ hy _)),← mul_pow,mul_assoc]
  apply (h.quad_upper hp hy _).trans
  apply pow_le_pow_left₀ (mul_nonneg h.bound (norm_nonneg _))
  rw [norm_sub_rev (fit x)]
  exact mul_le_mul_of_nonneg_left (h.fit_lip hp hf hx hy) h.bound

end Regular
end
end Lemmata.RLModelMismatch.NonlinearGTD
