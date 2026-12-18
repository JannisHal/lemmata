module

public import Lemmata.BoundedIndependence.HighRate.Family
public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Joint
public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Sharp
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! The bounds at one level of the explicit family, in the form of `FixedHost`: `Tower.Bounds`
(linear and real semidefinite formulations of maximum-weight bases with zero-one weights at
every factor up to `b`, together with the factor-two formulation with `2N+2` inequalities) and
`Tradeoff` (minimum-cost bases with zero-one costs at every factor `α ≥ 1`). -/
noncomputable section
open Finset
open FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid FixedHost.Rank.SplitMatroid.Power
open scoped Classical
open Real (exp log)
set_option linter.unusedSectionVars false
namespace HighRate
namespace Family

/-- Half the number of independent symbols. -/
abbrev half (a n : ℕ) : ℕ := degree a n / 2

/-- Absorb the constants of the finite estimate. -/
lemma absorb {δ₀ δ X s : ℝ} (hδ₀ : 0 < δ₀) (hδ : δ₀ ≤ δ) (hX : 0 < X)
    (hlog : 4 * log (216 / δ₀) ≤ X) (hs : 0 ≤ s) (h : δ * exp X ≤ 54 * (s + 1)^2) :
    exp (X/4) ≤ s := by
  by_contra hlt
  push Not at hlt
  have h1 : 1 ≤ exp (X/4) := Real.one_le_exp (by linarith)
  have h2 : (s + 1)^2 ≤ 4 * exp (X/2) := by
    have : s + 1 ≤ 2 * exp (X/4) := by linarith
    have h3 : (s+1)^2 ≤ (2 * exp (X/4))^2 := pow_le_pow_left₀ (by linarith) this 2
    have h4 : (2 * exp (X/4))^2 = 4 * exp (X/2) := by
      rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
    linarith
  have h5 : δ₀ * exp X ≤ 216 * exp (X/2) := by
    have : δ₀ * exp X ≤ δ * exp X := mul_le_mul_of_nonneg_right hδ (Real.exp_pos _).le
    nlinarith [Real.exp_pos (X/2)]
  have h6 : exp X = exp (X/2) * exp (X/2) := by rw [← Real.exp_add]; ring_nf
  rw [h6] at h5
  have h7 : δ₀ * exp (X/2) ≤ 216 := by
    have hp := Real.exp_pos (X/2)
    nlinarith
  have h8 : exp (X/2) ≤ 216 / δ₀ := by rw [le_div_iff₀ hδ₀]; linarith
  have h9 : X/2 ≤ log (216 / δ₀) := by
    rw [← Real.exp_le_exp, Real.exp_log (by positivity)]; exact h8
  have h10 : 0 < log (216 / δ₀) := Real.log_pos (by rw [lt_div_iff₀ hδ₀]; linarith)
  linarith

/-- The exponent at level `n` for the margin `β₀`. -/
def expo (β₀ : ℝ) (a n : ℕ) : ℝ := Rank.rate * (β₀ / (2 * bits n))^(3/2:ℝ) * half a n

variable {a n N : ℕ} (ha : 2 ≤ a) (C : Choice a n) (hN : grid a n ≤ N)
include ha

/-- **Maximization at one level.** -/
theorem bounds {b : ℝ} (hb1 : 1 ≤ b) (hb : b < 2)
    (hgap : 1/(a : ℝ) + 1/(rank a n : ℝ) ≤ (2 - b)/(4*b))
    (hh : bits n ≤ half a n) (hX : 4 * log (1728 / (2 - b)) ≤ expo ((2 - b)/4) a n)
    (hd : 0 < deficiency a n) :
    Tower.Bounds b (expo ((2 - b)/4) a n / (4 * N)) (mat ha C N hN) := by
  set β₀ : ℝ := (2 - b)/4 with hβ₀
  have hβ₀p : 0 < β₀ := by rw [hβ₀]; linarith
  have hβ₀1 : β₀ ≤ 1 := by rw [hβ₀]; linarith
  have hm := rank_pos ha n
  have hmr : (0:ℝ) < rank a n := by exact_mod_cast hm
  have hcaps := uniformCaps C.nodes (e := embed a n N hN) (σ := C.serial) (admissible ha C) hd
  obtain ⟨hr, ⟨F⟩⟩ := upper_two hcaps
  rw [Fintype.card_fin] at hr
  have hNpos : 0 < N := lt_of_lt_of_le (grid_pos ha n) hN
  refine ⟨rfl, hcaps, hr, ⟨F⟩, ⟨F.toSDP⟩, ?_⟩
  intro P R _ _ _ α hα hαb
  -- the margin for this factor
  set β : ℝ := 1 - α * (rank a n - deficiency a n : ℕ) / rank a n with hβ
  have hdm := deficiency_ratio ha n
  have hdr : deficiency a n ≤ rank a n :=
    (Nat.div_le_self _ _).trans (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
  have hβge : β₀ ≤ β := by
    have hfrac : ((rank a n - deficiency a n : ℕ) : ℝ) / rank a n ≤ 1/2 + (2 - b)/(4*b) := by
      rw [Nat.cast_sub hdr, sub_div, div_self hmr.ne']
      linarith
    have : α * ((rank a n - deficiency a n : ℕ) : ℝ) / rank a n ≤ b * (1/2 + (2 - b)/(4*b)) := by
      rw [mul_div_assoc]
      have h0 : 0 ≤ ((rank a n - deficiency a n : ℕ) : ℝ) / rank a n := by positivity
      calc α * (((rank a n - deficiency a n : ℕ) : ℝ) / rank a n)
          ≤ b * (((rank a n - deficiency a n : ℕ) : ℝ) / rank a n) := mul_le_mul_of_nonneg_right hαb h0
        _ ≤ b * (1/2 + (2 - b)/(4*b)) := mul_le_mul_of_nonneg_left hfrac (by linarith)
    have e : b * (1/2 + (2 - b)/(4*b)) = 1 - β₀ := by rw [hβ₀]; field_simp; ring
    rw [hβ]; linarith
  have hc : α * ((rank a n - deficiency a n : ℕ) : ℝ) ≤ (1 - β) * (rank a n : ℕ) := by
    have e : (1 - β) * (rank a n : ℕ) = α * ((rank a n - deficiency a n : ℕ) : ℝ) := by
      rw [hβ]; field_simp; ring
    exact e.ge
  -- the finite estimate with margin β₀
  set u : ℝ := β₀ / (2 * bits n) with hu
  have hbits : (0:ℝ) < bits n := by positivity
  have hup : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one (by positivity)]
    have : (1:ℝ) ≤ bits n := by simp
    linarith
  have hg : 0 + (bits n : ℝ) * u + β₀/2 ≤ β := by
    rw [hu]; field_simp; linarith
  have hfin := max_finite (P := P) (R := R) (v := C.nodes) (e := embed a n N hN) (σ := C.serial)
    (admissible ha C) hm (t := half a n)
    (by show 2 * (degree a n / 2) ≤ degree a n; have := Nat.div_mul_le_self (degree a n) 2; omega) hh
    (by linarith) hc (by linarith) hup hg
  have hspeed : Rank.rate * u^(3/2:ℝ) ≤ speed u := speed_bound hup hu1
  have hexpo : expo β₀ a n ≤ speed u * half a n := by
    unfold expo
    rw [← hu]
    exact mul_le_mul_of_nonneg_right hspeed (Nat.cast_nonneg _)
  have hXpos : 0 < expo β₀ a n := by
    have h1 : 0 < half a n := by
      have : 1 ≤ bits n := by simp
      omega
    unfold expo; have := Rank.rate_pos; positivity
  have key : ∀ s : ℕ, β₀/2 * exp (speed u * half a n) ≤ 54 * ((s:ℝ) + 1)^2 →
      exp (expo β₀ a n / (4 * N) * N) ≤ s := by
    intro s hs
    have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
    have e1 : expo β₀ a n / (4 * N) * N = expo β₀ a n / 4 := by field_simp
    rw [e1]
    have hlog : 4 * log (216 / (β₀/2)) ≤ expo β₀ a n := by
      have : 216 / (β₀/2) = 1728 / (2 - b) := by rw [hβ₀]; field_simp; ring
      rw [this]; exact hX
    have hs' : β₀/2 * exp (expo β₀ a n) ≤ 54 * ((s:ℝ) + 1)^2 :=
      le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexpo) (by positivity)) hs
    exact absorb (by positivity) le_rfl hXpos hlog (Nat.cast_nonneg _) hs'
  exact ⟨fun D => key _ (hfin.1 D), fun D => key _ (hfin.2 D)⟩

/-- **Minimum cost at one level**, with zero-one costs, at every factor `α ≥ 1`. -/
theorem tradeoff (hq : 1/(a : ℝ) + 1/(rank a n : ℝ) ≤ 1/4) (hh : bits n ≤ half a n) :
    Tradeoff (coefficient (bits n) ((half a n : ℝ) / N)) N (mat ha C N hN) := by
  intro P R _ _ _ α hα
  have hm := rank_pos ha n
  have hmr : (0:ℝ) < rank a n := by exact_mod_cast hm
  have hNpos : 0 < N := lt_of_lt_of_le (grid_pos ha n) hN
  have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
  obtain ⟨hu, hu1, hg⟩ := time (bits n) hα
  have hp : 0 < α := by linarith
  have hdm := deficiency_ratio ha n
  have hc : α * (1/(4*α) * (rank a n : ℕ)) ≤ deficiency a n := by
    have e : α * (1/(4*α) * (rank a n : ℕ)) = (rank a n : ℝ) / 4 := by field_simp
    rw [e]
    have : (1:ℝ)/4 ≤ (deficiency a n : ℝ) / rank a n := by linarith
    rw [le_div_iff₀ hmr] at this; linarith
  have hfin := min_finite (P := P) (R := R) (v := C.nodes) (e := embed a n N hN) (σ := C.serial)
    (admissible ha C) hm (t := half a n)
    (by show 2 * (degree a n / 2) ≤ degree a n; have := Nat.div_mul_le_self (degree a n) 2; omega) hh hp hc
    (div_nonneg zero_le_one (by linarith)) hu hg
  have hhalf : 0 < half a n := by
    have : 1 ≤ bits n := by simp
    omega
  have hκ : (0:ℝ) < (half a n : ℝ) / N := by positivity
  have hd : (half a n : ℝ) / N * N ≤ half a n := by field_simp; exact le_rfl
  exact ⟨fun D => combine hα hκ hd (hfin.1 D), fun D => combine hα hκ hd (hfin.2 D)⟩

end Family
end HighRate
