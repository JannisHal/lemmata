module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open Real (exp log)

open Filter Topology
open Improve

/-- An explicit absolute coefficient in the separated-support estimate. -/
def rate := (1/64 : ℝ)^(3/2:ℝ) / (4*(2*big+1))

lemma rate_pos : 0 < rate := by
  have := big_pos
  unfold rate
  positivity

lemma power_gain {η : ℝ} (h : 0 < η) (h' : η ≤ 1) :
    rate * η^(3/2:ℝ) ≤ growth η := by
  let r := rho (duration η / 16)
  have hr : 0 < r := rho_pos _
  have hr' : r ≤ 1 := rho_le (by linarith [duration_pos h h'])
  have hp : r^16 = 1 - η/2 := by
    rw [← rho_duration h']
    unfold r rho
    rw [← Real.exp_nat_mul]
    norm_num
    ring_nf
  have he := one_add_mul_le_pow (show -2 ≤ r-1 by linarith) 16
  rw [add_sub_cancel, hp] at he
  norm_num at he
  have hl : 1/64 * η ≤ (1-r)/(1+r) := by
    rw [le_div_iff₀ (by linarith : 0 < 1+r)]
    nlinarith
  unfold rate growth speed gain
  rw [div_mul_eq_mul_div,← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 1/64) h.le]
  exact div_le_div_of_nonneg_right (Real.rpow_le_rpow (by positivity) hl (by norm_num))
    (by linarith [big_pos])

def nearDegree (a : ℝ) := 1 - 3*a/2
def radiusAt (m a : ℝ) := ⌊m^(1-a)⌋₊

lemma radius_pos {m a : ℝ} (hm : 1 ≤ m) (ha : a ≤ 1) : 0 < radiusAt m a :=
  Nat.floor_pos.mpr (Real.one_le_rpow hm (by linarith))

lemma radius_bound {m a : ℝ} (hm : 1 ≤ m) (ha : a ≤ 1) :
    m^(1-a)/2 ≤ (radiusAt m a:ℝ) := by
  have hp : 1 ≤ (radiusAt m a:ℝ) := by exact_mod_cast radius_pos hm ha
  have he : m^(1-a) < (radiusAt m a:ℝ)+1 := Nat.lt_floor_add_one _
  linarith

lemma shift_bound {m a ρ : ℝ} (hm : 1 ≤ m) (ha : a ≤ 1) (hρ : 0 < ρ) :
    (ρ/2) * m^(-a) ≤ ρ * radiusAt m a / m := by
  have hm' : 0 < m := by linarith
  rw [le_div_iff₀ hm']
  have hh := radius_bound hm ha
  rw [sub_eq_add_neg,Real.rpow_add hm',Real.rpow_one] at hh
  linarith [mul_le_mul_of_nonneg_left hh hρ.le]

def coeffNear (κ ρ : ℝ) := rate * (ρ/2)^(3/2:ℝ) * κ
lemma coeffNear_pos {κ ρ : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ) : 0 < coeffNear κ ρ := by
  have := rate_pos
  unfold coeffNear
  positivity

lemma near_exponent {m a ρ κ η d : ℝ} (hm : 1 ≤ m) (ha : a ≤ 1) (hρ : 0 < ρ)
    (hκ : 0 < κ) (hd : κ*m ≤ d)
    (hη : ρ * radiusAt m a / m ≤ η) (hη' : η ≤ 1) :
    coeffNear κ ρ * m^nearDegree a ≤ growth η * d := by
  have hm' : 0 < m := by linarith
  have h0 := (shift_bound hm ha hρ).trans hη
  have hpos : 0 < (ρ/2)*m^(-a) := by positivity
  have he := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hpos.le h0
    (by norm_num : (0:ℝ) ≤ 3/2)) rate_pos.le).trans (power_gain (hpos.trans_le h0) hη')
  have hp := rate_pos
  refine le_trans (le_of_eq ?_) (mul_le_mul he hd (by positivity)
    (growth_pos (hpos.trans_le h0) hη').le)
  rw [coeffNear,Real.mul_rpow (by positivity : 0 ≤ ρ/2) (by positivity : 0 ≤ m^(-a)),
    ← Real.rpow_mul hm'.le,show nearDegree a = 1 + (-a)*(3/2) by unfold nearDegree; ring,
    Real.rpow_add hm',Real.rpow_one]
  ring

lemma absorb {b c K : ℝ} (hb : 0 < b) (hc : 0 < c) (hk : 0 < K) :
    ∀ᶠ m : ℝ in atTop, K*m ≤ exp (c*m^b) := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1/b) c hc).comp (tendsto_rpow_atTop hb)
  have he := h.eventually (gt_mem_nhds (show (0:ℝ) < 1/K by positivity))
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with m h hm
  change (m^b)^(1/b) * exp (-c*m^b) < 1/K at h
  rw [← Real.rpow_mul hm.le,show b*(1/b)=1 by field_simp,Real.rpow_one,
    neg_mul,Real.exp_neg,← div_eq_mul_inv,div_lt_div_iff₀ (by positivity) hk] at h
  linarith

lemma near_arithmetic {a ρ κ : ℝ} (ha : a < 2/3) (hρ : 0 < ρ) (hκ : 0 < κ) :
    ∀ᶠ m : ℝ in atTop, ∀ η d r : ℝ, ρ * radiusAt m a / m ≤ η → η ≤ 1 →
    κ*m ≤ d → η * exp (growth η * d) ≤ 36*(r+1) →
    exp (coeffNear κ ρ / 2 * m^nearDegree a) ≤ r := by
  have hc := coeffNear_pos hκ hρ
  have hb : 0 < nearDegree a := by unfold nearDegree; linarith
  have hh := absorb hb (by positivity : 0 < coeffNear κ ρ / 2) (by positivity : 0 < 72 / ρ)
  filter_upwards [hh,eventually_ge_atTop (1:ℝ)] with m h hm
  intro η d r hη hη' hd he
  let z := coeffNear κ ρ / 2 * m^nearDegree a
  change 72/ρ*m ≤ exp z at h
  have hm' : 0 < m := by linarith
  have h1 : ρ/m ≤ η := by
    refine le_trans ?_ hη
    apply div_le_div_of_nonneg_right _ hm'.le
    exact le_mul_of_one_le_right hρ.le
      (by exact_mod_cast radius_pos hm (by linarith : a ≤ 1))
  have hs : 72 ≤ η * exp z := by
    refine le_trans (le_of_eq ?_) (mul_le_mul h1 h (by positivity) (by linarith [show 0 < ρ/m by positivity]))
    field_simp
  have h2 : exp z * exp z ≤ exp (growth η * d) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    have hn := near_exponent hm (by linarith : a ≤ 1) hρ hκ hd hη hη'
    unfold z
    linarith
  have h3 := (mul_le_mul_of_nonneg_left h2 (show 0 ≤ η by
    linarith [show 0 < ρ/m by positivity])).trans he
  have hz : 1 ≤ exp z := Real.one_le_exp_iff.mpr (by unfold z; positivity)
  change exp z ≤ r
  linarith [mul_le_mul_of_nonneg_right hs (Real.exp_pos z).le]

section
variable {I V E R : Type} [DecidableEq I] [Fintype I] [Nonempty I]
  [DecidableEq V] [Fintype V] [AddCommGroup E] [Module ℝ E] [Fintype R]

def crossSlack (S : I → Finset V) (b : Cube I) (η : ℝ) (x y : Cube V) :=
  (crossWeight S b x y : ℝ)/Fintype.card I - η

theorem single_lp {S : I → Finset V} (b : Cube I) {d : ℕ} (hd : 1 ≤ d)
    (hi : IndependentTo S (2*d)) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (P : AffineLP (crossSlack S b η) E R) :
    η * exp (growth η * d) ≤ 36 * (Fintype.card R + 1 : ℝ) := by
  have h : NNFactors (fun x y => gap η (translate S b x) (evaluate S y)) (Option R) := by
    simp only [cross_gap]
    exact P.factor
  have he := separated (translate_uniform hi b) (evaluate_uniform hi) le_rfl hd hη hη' h
  rwa [Fintype.card_option,Nat.cast_add,Nat.cast_one] at he

/-- All common LPs for the prescribed affine slack family, with unrestricted
point encodings and after parameterizing any affine equalities. -/
def Hard (S : I → Finset V) (b : Cube I) (η B : ℝ) : Prop :=
  ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R],
    AffineLP (crossSlack S b η) E R → B ≤ Fintype.card R

lemma near_shift {m a ρ : ℝ} (hm : 1 ≤ m) (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hρ : 0 < ρ) (hρ' : ρ ≤ 1) :
    0 < ρ * radiusAt m a / m ∧ ρ * radiusAt m a / m ≤ 1 := by
  have hn := radius_pos hm ha'
  have hm' : 0 < m := by linarith
  refine ⟨by positivity,?_⟩
  rw [div_le_iff₀ hm',one_mul]
  have hb : (radiusAt m a : ℝ) ≤ m := by
    have hh := Real.rpow_le_rpow_of_exponent_le hm (by linarith : 1-a ≤ 1)
    rw [Real.rpow_one] at hh
    exact (Nat.floor_le (by positivity)).trans hh
  exact (mul_le_of_le_one_left (by positivity) hρ').trans hb

theorem near_lp {a ρ κ : ℝ} (ha : 0 ≤ a) (ha' : a < 2/3) (hρ : 0 < ρ) (hρ' : ρ ≤ 1)
    (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ M : ℕ, ∀ (I V : Type) [DecidableEq I] [Fintype I]
      [Nonempty I] [DecidableEq V] [Fintype V], M ≤ Fintype.card I →
      ∀ (S : I → Finset V) (d : ℕ), κ*Fintype.card I ≤ (d:ℝ) →
        IndependentTo S (2*d) → ∀ b,
        Hard S b (ρ * radiusAt (Fintype.card I) a / Fintype.card I)
          (exp (c * (Fintype.card I:ℝ)^nearDegree a)) := by
  obtain ⟨m,hm⟩ := eventually_atTop.1 (near_arithmetic ha' hρ hκ)
  obtain ⟨M,hM⟩ := exists_nat_gt m
  refine ⟨coeffNear κ ρ/2,half_pos (coeffNear_pos hκ hρ),M,?_⟩
  intro I V _ _ _ _ _ hsize S d hd hu b E R _ _ _ P
  have h := hM.le.trans (show (M:ℝ) ≤ Fintype.card I by exact_mod_cast hsize)
  have hc : 1 ≤ (Fintype.card I:ℝ) := by exact_mod_cast Fintype.card_pos (α := I)
  have hs := near_shift hc ha (by linarith) hρ hρ'
  have hd' : 1 ≤ d := by
    have hp : (0:ℝ) < d := lt_of_lt_of_le (by positivity) hd
    exact_mod_cast hp
  exact hm _ h _ _ _ le_rfl hs.2 hd (single_lp b hd' hu hs.1 hs.2 P)
end

end FixedHost.Rank
