module

public import Lemmata.BoundedIndependence.HighRate.Growth
public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Extensions
public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Growth
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Theorem D.1 and the explicit part of Theorem D.2. For a ratio function `A` (with `A n ≥ 2`)
the matroid on `Fin N` is the one of the largest level `n ≤ N` whose grid fits into `N`, padded
by elements outside all centers. Theorem D.1 uses `A n = max 2 ⌊log₂ (n+1)⌋`; the explicit part
of Theorem D.2 uses a constant ratio. -/
noncomputable section
open Finset
open FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid FixedHost.Rank.SplitMatroid.Power
open scoped Classical
open Real (exp log)
set_option linter.unusedSectionVars false
namespace HighRate
namespace Family

lemma self_lt_grid (a n : ℕ) (ha : 2 ≤ a) : n < grid a n := by
  have h1 : n < 2 ^ bits n :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by unfold bits; omega))
  have h2 : nodeCount n ≤ grid a n := by
    unfold grid len letters
    have : 1 ≤ a * bits n := Nat.one_le_iff_ne_zero.mpr (by unfold bits; positivity)
    calc nodeCount n = nodeCount n * 1 * 1 := by ring
      _ ≤ nodeCount n * (a * bits n) * (16 * a) := by gcongr; omega
  exact lt_of_lt_of_le h1 h2

lemma nodeCount_le_grid (a n : ℕ) (ha : 2 ≤ a) : nodeCount n ≤ grid a n := by
  unfold grid len letters
  have : 1 ≤ a * bits n := Nat.one_le_iff_ne_zero.mpr (by unfold bits; positivity)
  calc nodeCount n = nodeCount n * 1 * 1 := by ring
    _ ≤ nodeCount n * (a * bits n) * (16 * a) := by gcongr; omega

/-- `Tower.Bounds` is monotone in the rate. -/
lemma bounds_mono {N : ℕ} {M : Matroid (Fin N)} {b c c' : ℝ} (h : Tower.Bounds b c M)
    (hc : c' ≤ c) : Tower.Bounds b c' M := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, h5, fun P R _ _ _ α hα hαb => ?_⟩
  obtain ⟨hL, hS⟩ := h6 P R α hα hαb
  have hm : exp (c' * N) ≤ exp (c * N) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N))
  exact ⟨fun D => hm.trans (hL D), fun D => hm.trans (hS D)⟩

/-- `Tradeoff` is monotone in the rate. -/
lemma tradeoff_mono {E : Type} [DecidableEq E] {N : ℕ} {M : Matroid E} {c c' : ℝ}
    (h : Tradeoff c N M)
    (hc : c' ≤ c) : Tradeoff c' N M := by
  intro P R _ _ _ α hα
  obtain ⟨hL, hS⟩ := h P R α hα
  have hm : target c' N α ≤ target c N α := by
    unfold target
    apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg N)
  exact ⟨fun D => hm.trans (hL D), fun D => hm.trans (hS D)⟩

section Levels
variable (A : ℕ → ℕ) (hA : ∀ n, 2 ≤ A n) (C : ∀ n, Choice (A n) n)

/-- The level used for the ground size `N`: the largest `n ≤ N` whose grid fits into `N`. -/
def level (N : ℕ) : ℕ := Nat.findGreatest (fun n => grid (A n) n ≤ N) N

include hA

lemma level_fits {N : ℕ} (hN : grid (A 0) 0 ≤ N) : grid (A (level A N)) (level A N) ≤ N :=
  Nat.findGreatest_spec (P := fun n => grid (A n) n ≤ N) (Nat.zero_le N) hN

lemma level_ge {N n₀ : ℕ} (h : grid (A n₀) n₀ ≤ N) : n₀ ≤ level A N :=
  Nat.le_findGreatest ((self_lt_grid _ _ (hA n₀)).le.trans h) h

lemma lt_next (N : ℕ) : N < grid (A (level A N + 1)) (level A N + 1) := by
  by_cases hle : level A N + 1 ≤ N
  · have := Nat.findGreatest_is_greatest (P := fun n => grid (A n) n ≤ N) (Nat.lt_succ_self _) hle
    exact lt_of_not_ge this
  · have h1 : level A N ≤ N := Nat.findGreatest_le N
    have : level A N = N := by omega
    rw [this]
    exact (Nat.lt_succ_self N).trans (self_lt_grid _ _ (hA _))

/-- **The explicit matroid on `Fin N`.** -/
def family (N : ℕ) : Matroid (Fin N) :=
  if h : grid (A (level A N)) (level A N) ≤ N then mat (hA _) (C (level A N)) N h
  else Matroid.freeOn Set.univ

/-- **The independence test on `Fin N`.** -/
def oracle (N : ℕ) (W : Finset (Fin N)) : Bool :=
  if h : grid (A (level A N)) (level A N) ≤ N then test (C (level A N)) N h W else true

/-- The test decides independence for every `N`. -/
theorem oracle_iff (N : ℕ) (W : Finset (Fin N)) :
    oracle A C N W = true ↔ (family A hA C N).Indep W := by
  unfold oracle family
  split_ifs with h
  · exact test_iff _ _ _ h W
  · simp

lemma family_eq {N : ℕ} (h : grid (A (level A N)) (level A N) ≤ N) :
    family A hA C N = mat (hA _) (C (level A N)) N h := by
  unfold family; simp [h]

/-- **Assembly, maximization.** -/
theorem assemble_max {b : ℝ} (hb1 : 1 ≤ b) (hb : b < 2)
    (hsucc : ∀ n, grid (A (n + 1)) (n + 1) ≤ 256 * nodeCount n * A n ^ 2 * bits n)
    {n₀ : ℕ} (hcond : ∀ n ≥ n₀, 8 * A n ≤ nodeCount n ∧ bits n ≤ half (A n) n ∧
      1/(A n : ℝ) + 1/(rank (A n) n : ℝ) ≤ (2 - b)/(4*b) ∧
      4 * log (1728 / (2 - b)) ≤ expo ((2 - b)/4) (A n) n)
    {N : ℕ} (hN : grid (A n₀) n₀ ≤ N) (hN0 : grid (A 0) 0 ≤ N) :
    Tower.Bounds b (Rank.rate * ((2 - b)/4/2)^(3/2:ℝ) /
      (4096 * (A (level A N) : ℝ)^3 * (bits (level A N) : ℝ)^(5/2:ℝ))) (family A hA C N) := by
  set n := level A N with hn
  have hfit := level_fits A hA hN0
  have hge : n₀ ≤ n := level_ge A hA hN
  obtain ⟨hK, hh, hgap, hX⟩ := hcond n hge
  have ha := hA n
  have hd : 0 < deficiency (A n) n := by
    have hdm := deficiency_ratio ha n
    have hγ : (2 - b)/(4*b) ≤ 1/4 := by rw [div_le_iff₀ (by linarith)]; linarith
    have hm : (0:ℝ) < rank (A n) n := by exact_mod_cast rank_pos ha n
    have : (0:ℝ) < (deficiency (A n) n : ℝ) / rank (A n) n := by linarith
    have := (div_pos_iff_of_pos_right hm).mp this
    exact_mod_cast this
  rw [family_eq A hA C hfit]
  have H := bounds ha (C n) hfit hb1 hb hgap hh hX hd
  refine bounds_mono H ?_
  have hNpos : 0 < N := lt_of_lt_of_le (grid_pos ha n) hfit
  have hNle : N ≤ 256 * nodeCount n * A n ^ 2 * bits n := (lt_next A hA N).le.trans (hsucc n)
  exact expo_rate ha (by linarith) n N hK hNpos hNle

/-- **Assembly, minimum cost.** -/
theorem assemble_min
    (hsucc : ∀ n, grid (A (n + 1)) (n + 1) ≤ 256 * nodeCount n * A n ^ 2 * bits n)
    {n₀ : ℕ} (hcond : ∀ n ≥ n₀, 8 * A n ≤ nodeCount n ∧ bits n ≤ half (A n) n ∧
      1/(A n : ℝ) + 1/(rank (A n) n : ℝ) ≤ 1/4)
    {N : ℕ} (hN : grid (A n₀) n₀ ≤ N) (hN0 : grid (A 0) 0 ≤ N) :
    Tradeoff (Rank.rate * (1/16)^(3/2:ℝ) /
      (1024 * (A (level A N) : ℝ)^3 * (bits (level A N) : ℝ)^(5/2:ℝ))) N (family A hA C N) := by
  set n := level A N with hn
  have hfit := level_fits A hA hN0
  have hge : n₀ ≤ n := level_ge A hA hN
  obtain ⟨hK, hh, hq⟩ := hcond n hge
  have ha := hA n
  rw [family_eq A hA C hfit]
  have H := tradeoff ha (C n) hfit hq hh
  refine tradeoff_mono H ?_
  have hNpos : 0 < N := lt_of_lt_of_le (grid_pos ha n) hfit
  have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
  have hNle : (N:ℝ) ≤ 256 * nodeCount n * (A n : ℝ)^2 * bits n := by
    exact_mod_cast (lt_next A hA N).le.trans (hsucc n)
  have har : (0:ℝ) < A n := by exact_mod_cast (show 0 < A n by omega)
  have hb : (1:ℝ) ≤ bits n := by simp
  have hbp : (0:ℝ) < bits n := by linarith
  have hK0 : (0:ℝ) < nodeCount n := by positivity
  have hhalf := half_ge ha n hK
  -- base h ≥ 1/(16 h)
  have hbase : 1/(16 * (bits n : ℝ)) ≤ base (bits n) := by
    unfold base
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  have hpow : (1/(16 * (bits n : ℝ)))^(3/2:ℝ) ≤ base (bits n)^(3/2:ℝ) :=
    Real.rpow_le_rpow (by positivity) hbase (by norm_num)
  have e1 : (1/(16 * (bits n : ℝ)))^(3/2:ℝ) = (1/16)^(3/2:ℝ) / (bits n : ℝ)^(3/2:ℝ) := by
    rw [show 1/(16 * (bits n : ℝ)) = (1/16) / bits n by field_simp,
      Real.div_rpow (by norm_num) hbp.le]
  have h52 : (bits n : ℝ)^(5/2:ℝ) = (bits n : ℝ)^(3/2:ℝ) * bits n := by
    rw [show (5/2:ℝ) = 3/2 + 1 by norm_num, Real.rpow_add hbp, Real.rpow_one]
  have hr := Rank.rate_pos
  have h32 : (0:ℝ) < (bits n : ℝ)^(3/2:ℝ) := by positivity
  have hc0 : (0:ℝ) < (1/16:ℝ)^(3/2:ℝ) := by positivity
  unfold coefficient
  calc Rank.rate * (1/16)^(3/2:ℝ) / (1024 * (A n : ℝ)^3 * (bits n : ℝ)^(5/2:ℝ))
      = Rank.rate * ((1/16)^(3/2:ℝ) / (bits n : ℝ)^(3/2:ℝ)) *
          (((nodeCount n : ℝ) / (4 * A n)) / (256 * nodeCount n * (A n : ℝ)^2 * bits n)) := by
        rw [h52]; field_simp; ring
    _ ≤ Rank.rate * base (bits n)^(3/2:ℝ) * ((half (A n) n : ℝ) / N) := by
        rw [← e1]
        apply mul_le_mul (mul_le_mul_of_nonneg_left hpow hr.le) _ (by positivity)
          (mul_nonneg hr.le (Real.rpow_nonneg (base_pos _).le _))
        exact div_le_div₀ (by positivity) hhalf hNr hNle

end Levels

/-! ### Conditions that hold at all large levels -/

/-- Shape conditions whenever `A n ≤ h`. -/
lemma shape_cond (A : ℕ → ℕ) (hA : ∀ n, 2 ≤ A n) {n : ℕ} (hn : 9 ≤ n) (hAh : A n ≤ bits n) :
    8 * A n ≤ nodeCount n ∧ bits n ≤ half (A n) n := by
  have hh : 10 ≤ bits n := by unfold bits; omega
  have h4 := four_sq_le (bits n) (by omega)
  have h8 : 8 * bits n ≤ 4 * bits n ^ 2 := by nlinarith
  have hK : 8 * A n ≤ nodeCount n := by unfold nodeCount; omega
  refine ⟨hK, ?_⟩
  have hhalf := half_ge (hA n) n hK
  have har : (0:ℝ) < A n := by exact_mod_cast (show 0 < A n by have := hA n; omega)
  have hbr : (0:ℝ) < bits n := by positivity
  have h4r : (4:ℝ) * (bits n : ℝ)^2 ≤ nodeCount n := by exact_mod_cast h4
  have hAr : (A n : ℝ) ≤ bits n := by exact_mod_cast hAh
  have : (bits n : ℝ) ≤ (nodeCount n : ℝ) / (4 * A n) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  exact_mod_cast this.trans hhalf

/-- The exponent grows at least linearly in `h` whenever `A n ≤ h`. -/
lemma expo_linear (A : ℕ → ℕ) (hA : ∀ n, 2 ≤ A n) {β₀ : ℝ} (hβ : 0 ≤ β₀) {n : ℕ} (hn : 15 ≤ n)
    (hAh : A n ≤ bits n) :
    Rank.rate * (β₀ / 2)^(3/2:ℝ) * (bits n : ℝ) / 4 ≤ expo β₀ (A n) n := by
  have hh : 16 ≤ bits n := by unfold bits; omega
  obtain ⟨hK, -⟩ := shape_cond A hA (by omega) hAh
  have he := expo_ge (hA n) hβ n hK
  have hbr : (1:ℝ) ≤ bits n := by exact_mod_cast (show 1 ≤ bits n by omega)
  have hbp : (0:ℝ) < bits n := by linarith
  have har : (0:ℝ) < A n := by exact_mod_cast (show 0 < A n by have := hA n; omega)
  have hAr : (A n : ℝ) ≤ bits n := by exact_mod_cast hAh
  have hq : ((bits n : ℝ))^4 ≤ nodeCount n := by exact_mod_cast quart_le (bits n) hh
  have h32 : (bits n : ℝ)^(3/2:ℝ) ≤ (bits n : ℝ)^2 := by
    have := Real.rpow_le_rpow_of_exponent_le hbr (show (3/2:ℝ) ≤ 2 by norm_num)
    rwa [Real.rpow_two] at this
  have h32p : (0:ℝ) < (bits n : ℝ)^(3/2:ℝ) := by positivity
  have hr := Rank.rate_pos
  have hc : 0 ≤ Rank.rate * (β₀ / 2)^(3/2:ℝ) := by positivity
  refine le_trans ?_ he
  rw [le_div_iff₀ h32p]
  have key : (bits n : ℝ) / 4 * (bits n : ℝ)^(3/2:ℝ) ≤ (nodeCount n : ℝ) / (4 * A n) := by
    rw [le_div_iff₀ (by positivity)]
    have : (bits n : ℝ) / 4 * (bits n : ℝ)^(3/2:ℝ) * (4 * A n) ≤ (bits n : ℝ)^4 := by
      calc (bits n : ℝ) / 4 * (bits n : ℝ)^(3/2:ℝ) * (4 * A n)
          = (bits n : ℝ) * (bits n : ℝ)^(3/2:ℝ) * A n := by ring
        _ ≤ (bits n : ℝ) * (bits n : ℝ)^2 * bits n := by gcongr
        _ = (bits n : ℝ)^4 := by ring
    linarith
  calc Rank.rate * (β₀ / 2)^(3/2:ℝ) * (bits n : ℝ) / 4 * (bits n : ℝ)^(3/2:ℝ)
      = Rank.rate * (β₀ / 2)^(3/2:ℝ) * ((bits n : ℝ) / 4 * (bits n : ℝ)^(3/2:ℝ)) := by ring
    _ ≤ Rank.rate * (β₀ / 2)^(3/2:ℝ) * ((nodeCount n : ℝ) / (4 * A n)) :=
        mul_le_mul_of_nonneg_left key hc

lemma expo_cond (A : ℕ → ℕ) (hA : ∀ n, 2 ≤ A n) {β₀ : ℝ} (hβ : 0 < β₀) (T : ℝ) {n₁ : ℕ}
    (hAh : ∀ n ≥ n₁, A n ≤ bits n) :
    ∃ n₀, ∀ n ≥ n₀, T ≤ expo β₀ (A n) n := by
  have hr := Rank.rate_pos
  set c := Rank.rate * (β₀ / 2)^(3/2:ℝ) with hc
  have hcp : 0 < c := by positivity
  refine ⟨max (max n₁ 15) ⌈4 * T / c⌉₊, fun n hn => ?_⟩
  have h1 : n₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
  have h2 : 15 ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
  have h3 : ⌈4 * T / c⌉₊ ≤ n := le_trans (le_max_right _ _) hn
  have hl := expo_linear A hA hβ.le h2 (hAh n h1)
  have hT : 4 * T / c ≤ bits n := by
    have := Nat.le_ceil (4 * T / c)
    have h3' : (⌈4 * T / c⌉₊ : ℝ) ≤ n := by exact_mod_cast h3
    have : (n : ℝ) ≤ bits n := by unfold bits; push_cast; linarith
    linarith
  have : T ≤ c * bits n / 4 := by
    rw [div_le_iff₀ hcp] at hT
    linarith
  linarith

/-- The ratio function of Theorem D.1 tends to infinity. -/
lemma ratio_cond {γ : ℝ} (hγ : 0 < γ) :
    ∃ n₀, ∀ n ≥ n₀, 1/(ratio n : ℝ) + 1/(rank (ratio n) n : ℝ) ≤ γ := by
  set M := ⌈2/γ⌉₊ + 1 with hM
  refine ⟨2 ^ M, fun n hn => ?_⟩
  have hMγ : 2/γ < M := by
    have := Nat.le_ceil (2/γ)
    rw [hM]; push_cast; linarith
  have hMpos : (0:ℝ) < M := by positivity
  have hinv : 2 / (M:ℝ) ≤ γ := by
    rw [div_le_iff₀ hMpos]; rw [div_lt_iff₀ hγ] at hMγ; linarith
  have hlog : M ≤ Nat.log 2 (bits n) :=
    Nat.le_log_of_pow_le (by norm_num) (by unfold bits; omega)
  have hr : M ≤ ratio n := le_trans hlog (le_max_right _ _)
  have hrank : M ≤ rank (ratio n) n := by
    have h1 : M < 2 ^ M := Nat.lt_two_pow_self
    have h2 : 2 ^ M ≤ nodeCount n := by
      unfold nodeCount bits
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : nodeCount n ≤ rank (ratio n) n := by
      unfold rank len
      have : 1 ≤ ratio n * bits n := Nat.one_le_iff_ne_zero.mpr (by
        have := ratio_ge n; unfold bits; positivity)
      calc nodeCount n = nodeCount n * 1 := by ring
        _ ≤ nodeCount n * (ratio n * bits n) := by gcongr
    omega
  have e1 : 1/(ratio n : ℝ) ≤ 1/M := one_div_le_one_div_of_le hMpos (by exact_mod_cast hr)
  have e2 : 1/(rank (ratio n) n : ℝ) ≤ 1/M := one_div_le_one_div_of_le hMpos (by exact_mod_cast hrank)
  have : 1/(M:ℝ) + 1/M = 2/M := by ring
  linarith

/-- For a fixed ratio the conditions hold once `1/a` is below the required margin. -/
lemma fixed_cond {a : ℕ} {γ : ℝ} (hγ : 1/(a:ℝ) < γ) (ha : 2 ≤ a) :
    ∃ n₀, ∀ n ≥ n₀, 1/(a : ℝ) + 1/(rank a n : ℝ) ≤ γ := by
  set ε := γ - 1/(a:ℝ) with hε
  have hεp : 0 < ε := by rw [hε]; linarith
  refine ⟨⌈1/ε⌉₊, fun n hn => ?_⟩
  have h1 : (n:ℝ) ≥ 1/ε := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
  have h2 : (n:ℝ) + 1 ≤ rank a n := by
    have : n + 1 ≤ rank a n := by
      unfold rank len
      have hb : n + 1 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le
      have : 1 ≤ a * bits n := Nat.one_le_iff_ne_zero.mpr (by unfold bits; positivity)
      calc n + 1 ≤ 2 ^ (n+1) := hb
        _ = nodeCount n * 1 := by unfold nodeCount bits; ring
        _ ≤ nodeCount n * (a * bits n) := by gcongr
    exact_mod_cast this
  have h3 : 1/(rank a n : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by linarith)]
    have : 1 ≤ ε * n := by rw [ge_iff_le, div_le_iff₀ hεp] at h1; linarith
    nlinarith
  linarith

end Family
end HighRate
