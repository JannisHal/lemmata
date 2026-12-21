module

public import Lemmata.RiemannianOptimism.Proof.Plain.Round

@[expose] public section

namespace Lemmata.RiemannianOptimism.Plain

open Lemmata.Riemannian

noncomputable section Price

/-- The only logarithm in the per-round bound. -/
def logFactor (Z c : ℝ) := Real.log (400000*c*Z^3)

theorem logFactor_nonneg {Z c : ℝ} (hz : 1 ≤ Z) (hc : 1 ≤ c) : 0 ≤ logFactor Z c := by
  have h : (1:ℝ) ≤ 400000*c := by linarith
  exact Real.log_nonneg (one_le_mul_of_one_le_of_one_le h (one_le_pow₀ hz))

/-- Uniform charge and a second bound which retains the *observed* radius
in the polynomial term. Neither `R` nor `C` enters `budget`. -/
theorem budget_bound {L κ R r c C : ℝ} (hL : 0 < L) (hk : κ ≤ 0) (hr : 0 ≤ r)
    (hb : r ≤ R/2) (hc : 1 ≤ c) (hC : c ≤ C) : (
    let Z := zeta κ R
    let n : ℝ := budget L κ r c
    2+4*n ≤ 6+8*Z*logFactor Z C ∧
      2+4*n ≤ 6+(5+12*r*Real.sqrt (-κ))*logFactor Z C) := by
  intro Z n
  have hR : 0 ≤ R := by linarith only [hr,hb]
  have hz : 1 ≤ Z := one_le_zeta κ hR
  have hZ := zero_lt_one.trans_le hz
  have hc' := zero_lt_one.trans_le hc
  have hk' : 0 ≤ -κ := neg_nonneg.mpr hk
  have ht := logFactor_nonneg hz (hc.trans hC)
  let K := condition κ r
  let m := c * (37 + 2385*r^2 * -κ)
  have hm : 1 ≤ m := one_le_unconstrained hk hc
  have hm' := zero_lt_one.trans_le hm
  have hK : 1 ≤ K := by unfold K condition; linarith only [one_le_zeta κ (by positivity : 0 ≤ 3*r)]
  have hK' := zero_lt_one.trans_le hK
  have hKe : K ≤ 2*Z := by
    have H := (zeta_mono κ (by positivity : 0 ≤ 3*r) (by linarith : 3*r ≤ 3/2*R)).trans
      (zeta_mul_le κ (by norm_num : (1:ℝ) ≤ 3/2) hR)
    unfold K condition; change zeta κ (3*r) ≤ 3/2*Z at H; linarith only [hz,H]
  have hKe' : K ≤ 5/4+3*r*Real.sqrt (-κ) := by
    unfold K condition; linarith only [zeta_le κ (by positivity : 0 ≤ 3*r)]
  have hmu : m ≤ C*(634*Z^2) := by
    have hb' : r*Real.sqrt (-κ) ≤ Z/2 := by
      have := le_zeta κ hR
      unfold Z; linarith only [this,mul_le_mul_of_nonneg_right hb (Real.sqrt_nonneg (-κ))]
    have hb'' := pow_le_pow_left₀ (by positivity) hb' 2
    rw [mul_pow,Real.sq_sqrt hk'] at hb''
    unfold m
    exact mul_le_mul hC (by nlinarith only [hb'',one_le_pow₀ (n := 2) hz])
      (by positivity) (zero_le_one.trans (hc.trans hC))
  have hl : Real.log (256*K*m) ≤ logFactor Z C := by
    apply Real.log_le_log (by positivity)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hKe (by norm_num : (0:ℝ) ≤ 256)) hmu
      hm'.le (by positivity)).trans ?_
    have hC' := hc'.trans_le hC
    linarith only [show 0 ≤ C*Z^3 by positivity]
  have hstep : K / (1/(4*L) * riodaPrecisionUnconstrained L κ r c / 8) = 256*K*m := by
    have h := two_mul_riodaPrecisionUnconstrained (R := r) hL hk hc
    change 2 * (1/(4*L)) * _ = 1/(16*m) at h
    rw [mul_assoc] at h
    rw [show 1/(4*L) * riodaPrecisionUnconstrained L κ r c = 1/(16*m)/2 by linarith only [h]]
    field_simp; ring
  have hn : n ≤ K*logFactor Z C+1 := by
    change (⌈K * Real.log (K / (1/(4*L) * riodaPrecisionUnconstrained L κ r c / 8))⌉₊ : ℝ) ≤ _
    rw [hstep]
    exact (Nat.cast_le.mpr (Nat.ceil_le_ceil (mul_le_mul_of_nonneg_left hl hK'.le))).trans
      (Nat.ceil_lt_add_one (mul_nonneg hK'.le ht)).le
  constructor
  · linarith only [hn,mul_le_mul_of_nonneg_right hKe ht]
  · linarith only [hn,mul_le_mul_of_nonneg_right hKe' ht]

/-- `w` is a comparison weight, not used to compute the rounds. The update
of the weight exactly cancels the next squared distance. -/
structure Schedule (L μ : ℝ) (c Δ w : ℕ → ℝ) : Prop where
  one : ∀ i, 1 ≤ c i
  pos : ∀ i, 0 < Δ i
  small : ∀ i, Δ i ≤ 1
  prec : ∀ i, (Δ i)⁻¹ ≤ 2*c i
  first : w 0 ≤ 2
  lower : ∀ i, 1 ≤ w i
  next : ∀ i, w (i+1) = w i*(1+μ/(8*L)-Δ i)

def convex (i : ℕ) := 2*((i:ℝ)+2)^2

def slack (i : ℕ) := (((i:ℝ)+2)^2)⁻¹

def weight (i : ℕ) := ((i:ℝ)+2)/((i:ℝ)+1)

theorem convex_spec (L : ℝ) : Schedule L 0 convex slack weight := by
  refine ⟨?_,fun i => by unfold slack; positivity,?_,?_,by norm_num [weight],?_,?_⟩
  · intro i; unfold convex; nlinarith [Nat.cast_nonneg (α := ℝ) i]
  · intro i; exact inv_le_one_of_one_le₀ (by nlinarith [Nat.cast_nonneg (α := ℝ) i])
  · intro i; unfold slack convex; rw [inv_inv]; nlinarith only [sq_nonneg ((i:ℝ)+2)]
  · intro i; unfold weight; rw [le_div_iff₀ (by positivity)]; linarith
  · intro i; unfold weight slack; push_cast; rw [zero_div,add_zero]
    rw [show (i:ℝ)+1+1 = i+2 by ring]; field_simp; ring

def strong (L μ : ℝ) (_ : ℕ) := 8*L/μ

def ratio (L μ : ℝ) := 1+μ/(16*L)

theorem strong_spec {L μ : ℝ} (hμ : 0 < μ) (h : μ ≤ L) :
    Schedule L μ (strong L μ) (fun _ => μ/(16*L)) (fun i => (ratio L μ)^i) := by
  have hL := hμ.trans_le h
  have hp : 0 < μ/(16*L) := by positivity
  refine ⟨fun _ => (le_div_iff₀ hμ).mpr (by linarith),fun _ => hp,
    fun _ => (div_le_one (by positivity)).mpr (by linarith),?_,by norm_num,
    fun _ => one_le_pow₀ (by unfold ratio; linarith),?_⟩
  · intro i; unfold strong; rw [inv_div]; exact le_of_eq (by ring)
  · intro i; rw [pow_succ]; unfold ratio; ring

end Price
end Lemmata.RiemannianOptimism.Plain
