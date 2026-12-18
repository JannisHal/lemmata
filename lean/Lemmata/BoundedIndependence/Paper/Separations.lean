module

public import Lemmata.BoundedIndependence.Paper.Affine
public import Mathlib

/-!
# Two separations on the full Boolean cube (Theorems 7.4 and 7.5 of the companion paper)
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset Real Filter Topology

namespace Paper.Separations
open Precision

/-- A lower bound `L ≤ log(1 + 2r)` for every nonnegative factorization with `r` terms bounds the
nonnegative rank from below by `(e^L - 1)/2`. -/
lemma rank_ge {X Y : Type} (M : X → Y → ℝ) (L : ℝ)
    (h : ∀ (ι : Type) [Fintype ι] (A : ι → X → ℝ) (B : ι → Y → ℝ), (∀ l x, 0 ≤ A l x) →
      (∀ l y, 0 ≤ B l y) → (∀ x y, M x y = ∑ l, A l x * B l y) →
      L ≤ log (1 + 2 * Fintype.card ι)) :
    (⌈(exp L - 1)/2⌉₊ : ℕ∞) ≤ Lemmata.ExtendedFormulations.nonnegRank (M : Matrix X Y ℝ) := by
  apply Lemmata.ExtendedFormulations.enat_le_of_forall_nat
  intro r hr
  obtain ⟨I, _, hI, ⟨F⟩⟩ := LemmataBridge.rankLE_iff.mpr hr
  have hL := h I F.left F.right F.left_nn F.right_nn F.expand
  have hI' : (Fintype.card I : ℝ) ≤ r := by exact_mod_cast hI
  have h1 : exp L ≤ 1 + 2 * r := by
    have := (exp_le_exp.mpr hL).trans_eq (exp_log (by positivity))
    linarith
  exact_mod_cast Nat.ceil_le.mpr (by linarith)

/-- `log` of a shifted natural number is negligible against any positive power. -/
lemma log_small (a b c r : ℝ) (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ n : ℕ in atTop, a + b * log ((n:ℝ) + 1) < c * (n:ℝ)^r := by
  have hlo := (isLittleO_log_rpow_atTop hr).comp_tendsto
    (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ))))
  set ε := c / (4 * 2^r * (|b| + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hbound := hlo.bound hεpos
  have hpow : Tendsto (fun n : ℕ => (n:ℝ)^r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  filter_upwards [hbound, hpow.eventually_gt_atTop (4 * |a| / c), eventually_ge_atTop 1]
    with n hn hna hn1
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hlog0 : (0:ℝ) ≤ log ((n:ℝ) + 1) := log_nonneg (by linarith)
  simp only [Function.comp, Real.norm_eq_abs] at hn
  rw [abs_of_nonneg hlog0, abs_of_nonneg (by positivity)] at hn
  have h2 : ((n:ℝ) + 1)^r ≤ 2^r * (n:ℝ)^r := by
    rw [← mul_rpow (by norm_num) (by positivity)]
    exact rpow_le_rpow (by positivity) (by linarith) hr.le
  have hp : 0 < (n:ℝ)^r := rpow_pos_of_pos (by linarith) r
  have h3 : b * log ((n:ℝ) + 1) ≤ (|b| + 1) * log ((n:ℝ) + 1) :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self b]) hlog0
  have h4 : (|b| + 1) * log ((n:ℝ) + 1) ≤ c/4 * (n:ℝ)^r := by
    calc (|b| + 1) * log ((n:ℝ) + 1) ≤ (|b| + 1) * (ε * ((n:ℝ) + 1)^r) :=
          mul_le_mul_of_nonneg_left hn (by positivity)
      _ ≤ (|b| + 1) * (ε * (2^r * (n:ℝ)^r)) := by gcongr
      _ = c/4 * (n:ℝ)^r := by rw [hε]; field_simp
  have h5 : a < c/2 * (n:ℝ)^r := by
    have h6 : 4 * |a| < c * (n:ℝ)^r := by rw [div_lt_iff₀ hc] at hna; linarith
    nlinarith [le_abs_self a, abs_nonneg a]
  have hcp : 0 < c * (n:ℝ)^r := mul_pos hc hp
  linarith

/-- Polynomials with natural coefficients grow polynomially. -/
lemma poly_bound (B : Polynomial ℕ) : ∃ K e : ℕ, ∀ n : ℕ, B.eval n ≤ K * (n+1)^e := by
  refine ⟨B.eval 1, B.natDegree, fun n => ?_⟩
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  apply Nat.mul_le_mul_left
  calc n^i ≤ (n+1)^i := Nat.pow_le_pow_left (by omega) i
    _ ≤ (n+1)^B.natDegree := Nat.pow_le_pow_right (by omega) (by simpa [Nat.lt_succ_iff] using hi)

/-- The logarithm of a polynomial budget. -/
lemma log_budget (B : Polynomial ℕ) : ∃ a b : ℝ, ∀ n : ℕ,
    log (1 + 2 * (2 * ((B.eval n : ℕ) : ℝ)) * (2 * ((B.eval n : ℕ) : ℝ) + 2)) ≤ a + b * log ((n:ℝ) + 1) := by
  obtain ⟨K, e, hK⟩ := poly_bound B
  refine ⟨log (9 * ((K:ℝ) + 1)^2), 2 * e, fun n => ?_⟩
  have hb : ((B.eval n : ℕ) : ℝ) ≤ K * ((n:ℝ) + 1)^e := by exact_mod_cast hK n
  have hb0 : (0:ℝ) ≤ B.eval n := by positivity
  have hn : (1:ℝ) ≤ (n:ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hpe : (1:ℝ) ≤ ((n:ℝ) + 1)^e := one_le_pow₀ hn
  have h1 : 1 + 2 * (2 * ((B.eval n : ℕ) : ℝ)) * (2 * ((B.eval n : ℕ) : ℝ) + 2) ≤
      9 * ((K:ℝ) + 1)^2 * ((n:ℝ) + 1)^(2*e) := by
    have hb' : ((B.eval n : ℕ) : ℝ) + 1 ≤ ((K:ℝ) + 1) * ((n:ℝ) + 1)^e := by nlinarith
    have : 1 + 2 * (2 * ((B.eval n : ℕ) : ℝ)) * (2 * ((B.eval n : ℕ) : ℝ) + 2) ≤ 9 * (((B.eval n : ℕ) : ℝ) + 1)^2 := by
      nlinarith
    calc _ ≤ 9 * (((B.eval n : ℕ) : ℝ) + 1)^2 := this
      _ ≤ 9 * (((K:ℝ) + 1) * ((n:ℝ) + 1)^e)^2 := by gcongr
      _ = 9 * ((K:ℝ) + 1)^2 * ((n:ℝ) + 1)^(2*e) := by ring
  calc log (1 + 2 * (2 * ((B.eval n : ℕ) : ℝ)) * (2 * ((B.eval n : ℕ) : ℝ) + 2))
      ≤ log (9 * ((K:ℝ) + 1)^2 * ((n:ℝ) + 1)^(2*e)) := log_le_log (by positivity) h1
    _ = log (9 * ((K:ℝ) + 1)^2) + (2 * e : ℕ) * log ((n:ℝ) + 1) := by
        rw [log_mul (by positivity) (by positivity), log_pow]
    _ = _ := by push_cast; ring

end Paper.Separations

end Lemmata.BoundedIndependence
