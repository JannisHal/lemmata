module

public import Lemmata.RiemannianOptimism.Proof.Plain.LocalGD

@[expose] public section

namespace Lemmata.RiemannianOptimism.Plain

open Lemmata.Riemannian
open scoped RealInnerProductSpace

noncomputable section Scalar

variable {M : Type*} [MetricSpace M] {T : M → Type*} [∀ x, NormedAddCommGroup (T x)]
  [∀ x, InnerProductSpace ℝ (T x)] [GeodesicSpace M T]

def value (h : M → ℝ) (γ : ℝ) (x y : M) := γ*h y + dist y x^2/2

/-- The gradient of the proximal objective multiplied by `γ`, so that its
strong modulus is one. The second term uses only the log map. -/
def field (g : ∀ x, T x) (γ : ℝ) (x y : M) := γ • g y - logMap y x

/-- Updates needed for the scaled gradient criterion at `t = γ ε`. -/
def steps (K t : ℝ) : ℕ := ⌈K * Real.log (K/(t/8))⌉₊

theorem steps_spec {K t : ℝ} (hK : 1 ≤ K) (ht : 0 < t) {n : ℕ} (hn : steps K t ≤ n) :
    K*(1-K⁻¹)^n ≤ t/8 := by
  have hk := zero_lt_one.trans_le hK
  have hq : 1-K⁻¹ ≤ Real.exp (-K⁻¹) := by linarith only [Real.add_one_le_exp (-K⁻¹)]
  have he := pow_le_pow_left₀ (sub_nonneg.mpr (inv_le_one_of_one_le₀ hK)) hq n
  rw [← Real.exp_nat_mul,mul_neg] at he
  refine (mul_le_mul_of_nonneg_left he hk.le).trans ?_
  apply Lemmata.RiemannianMinMax.Proof.mul_exp_neg_le_of_log_le hk.le (by positivity)
  rw [← div_eq_mul_inv,le_div_iff₀ hk,mul_comm]
  exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)

private theorem small {t a d r : ℝ} (ht : 0 < t) (htu : t ≤ 1/2) (hr : 0 ≤ r)
    (ha : a^2 ≤ t/8*r^2) (hd : r ≤ a + 5/4*d) :
    r ≤ 2*d ∧ (1+2*t)*a^2 ≤ t*d^2 := by
  have har : a ≤ r/4 := le_quarter_of_sq_le hr (by linarith only [htu]) ha
  have hrd : r ≤ 2*d := by linarith only [hd,har,hr]
  refine ⟨hrd,?_⟩
  have hm := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrd 2) ht.le
  linarith only [hm,ha,mul_le_mul_of_nonneg_right htu (sq_nonneg a)]

variable {X : Set M} {h : M → ℝ} {g : ∀ x, T x} {x : M} {K B γ L ε : ℝ}

private theorem gradient_test (hγ : 0 < γ) (hL : γ*L ≤ 1/4) (hε : 0 < ε) (htu : γ*ε ≤ 1/2)
    (hl : GLipschitzGradOn X g L) (hx : x ∈ X) {u : M} (hu : u ∈ X)
    (ha : ‖field g γ x u‖^2 ≤ γ*ε/8*(γ*‖g x‖)^2) :
    ‖g u - γ⁻¹ • logMap u x‖^2 ≤ ε * dist x u^2 / (γ+2*γ^2*ε) := by
  have h₁ := mul_le_mul_of_nonneg_left (norm_grad_le_of_lipschitz hl hu hx) hγ.le
  have h₂ := norm_sub_le (field g γ x u) (-logMap u x)
  rw [field,sub_neg_eq_add,sub_add_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos hγ,
    norm_neg,norm_logMap,dist_comm u x] at h₂
  have hd : γ*‖g x‖ ≤ ‖field g γ x u‖ + 5/4*dist x u := by
    unfold field; linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hL (dist_nonneg (x := x) (y := u))]
  have hh := (small (by positivity) htu (by positivity) ha hd).2
  have he : field g γ x u = γ • (g u - γ⁻¹ • logMap u x) := by
    rw [field,smul_sub,smul_inv_smul₀ hγ.ne']
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hγ,mul_pow] at hh
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ hγ
  linarith only [hh]

/-- A scaled proximal gradient run. The whole path stays in the smaller
observable ball. Completeness supplies an exact proximal witness for the proof;
the finite output meets both the observable gradient test and the relative gap. -/
theorem solve_spec [HasExpMap M T] [CompleteSpace M] {κ κ' : ℝ} (hU : CosineUpper M κ)
    (hLow : CosineLower M κ') (hκ : κ' ≤ 0) {X : Set M} (hX : GConvexSet X)
    {h : M → ℝ} {g : ∀ x, T x} {x : M} {γ L B K ε : ℝ} (hγ : 0 < γ) (hL : γ*L ≤ 1/4)
    (hc : GConvexOn X h g) (hl : GLipschitzGradOn X g L)
    (hB : 2*(γ*‖g x‖) ≤ B) (hball : Metric.closedBall x B ⊆ X)
    (hK : 1 ≤ K) (hs : γ*L+zeta κ B ≤ K) (hε : 0 < ε) (ht : γ*ε ≤ 1/2)
    {n : ℕ} (hn : steps K (γ*ε) ≤ n) : (
    let u := gd (field g γ x) K x
    (∀ i, u i ∈ X ∧ dist (u i) x ≤ 2*(γ*‖g x‖)) ∧
      ‖g (u n) - γ⁻¹ • logMap (u n) x‖^2 ≤ ε * dist x (u n)^2 / (γ+2*γ^2*ε) ∧
      ∃ q, IsProximalPoint X h γ x q ∧ dist q x ≤ γ*‖g x‖ ∧
        h (u n) + dist (u n) x^2/(2*γ) ≤ h q + dist q x^2/(2*γ) + ε*dist x q^2) := by
  intro u
  have hx := hball (Metric.mem_closedBall_self ((by positivity : 0 ≤ 2*(γ*‖g x‖)).trans hB))
  have hsc : StronglyGConvexOn X (value h γ x) (field g γ x) 1 := by
    simpa only [← sub_eq_add_neg,mul_zero,zero_add] using!
      ((gConvexOn_iff.mp hc).smul hγ.le).add (hLow.stronglyGConvexOn_sqDist_of_nonpos hκ x X)
  have hsm : GSmoothOn (Metric.closedBall x B) (value h γ x) (field g γ x) K := by
    have H := ((hl.gSmoothOn (gConvexOn_iff.mp hc) hX).mono hball).smul hγ.le
    simpa only [← sub_eq_add_neg] using! (H.add (hU.gSmoothOn_sqDist x B)).of_le hs
  have he : ‖field g γ x x‖ = γ*‖g x‖ := by
    rw [field,logMap_self,sub_zero,norm_smul,Real.norm_eq_abs,abs_of_pos hγ]
  have hb : 2*‖field g γ x x‖ ≤ B := by rwa [he]
  have r := gd_rate hsc hsm hK hb hball
  have hm (i : ℕ) : u i ∈ X := hball (r i).1
  have ha : ‖field g γ x (u n)‖^2 ≤ γ*ε/8*(γ*‖g x‖)^2 := by
    have H := (r n).2.2.2
    rw [he] at H
    exact H.trans (mul_le_mul_of_nonneg_right (steps_spec hK (by positivity) hn) (sq_nonneg _))
  have htest := gradient_test hγ hL hε ht hl hx (hm n) ha
  obtain ⟨q,hq,_,hd,hmin⟩ := gd_limit hsc hsm hK hb hball
  rw [he] at hd
  have hprox : IsProximalPoint X h γ x q := by
    refine ⟨hq,fun y hy => ?_⟩
    have H := hmin y hy
    unfold value at H
    field_simp
    linarith only [H]
  refine ⟨fun i => ⟨hm i,?_⟩,htest,q,hprox,hd,
    prox_gradient_criterion_aux hU hLow hκ hX hγ hε.le hc hprox (hm n) htest⟩
  have h₁ : value h γ x (u i) ≤ value h γ x x := (r i).2.1
  have h₂ := hsc x hx _ (hm i)
  have hi := real_inner_le_norm (-field g γ x x) (logMap x (u i))
  rw [inner_neg_left,norm_neg,he,norm_logMap] at hi
  rw [dist_comm]
  by_contra! hgt
  nlinarith only [h₁,h₂,hi,mul_lt_mul_of_pos_right hgt (lt_of_le_of_lt (by positivity) hgt)]

end Scalar
end Lemmata.RiemannianOptimism.Plain
