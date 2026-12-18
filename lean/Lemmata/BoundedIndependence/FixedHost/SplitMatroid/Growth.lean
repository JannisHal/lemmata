module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Tradeoff
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Extract a direct lower bound for all α ≤ K N^a with a < 2/3.
Taking a = 0 allows any fixed factor on a single sequence of matroids.
-/
open Power
open Filter Topology
variable {c K a α n s : ℝ}

def constant (c K : ℝ) := c / (4*K^(3/2:ℝ))

lemma exponent (hc : 0 < c) (hK : 0 < K) (hn : 1 ≤ n) (ha : 1 ≤ α) (h : α ≤ K*n^a) :
    4*(constant c K * n^nearDegree a) ≤ c*n/α^(3/2:ℝ) := by
  have hn' : 0 < n := by linarith
  have hα : 0 < α := by linarith
  have ht := Real.rpow_le_rpow hα.le h (by norm_num : (0:ℝ) ≤ 3/2)
  refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_left (by positivity)
    (by positivity) ht)
  rw [Real.mul_rpow hK.le (by positivity),← Real.rpow_mul hn'.le,constant,
    show nearDegree a = 1 - a*(3/2) by unfold nearDegree; ring,
    Real.rpow_sub hn',Real.rpow_one]
  field_simp

lemma four (x : ℝ) (hx : 0 < x) (hα : 0 < α) (hs : 0 ≤ s)
    (hh : 1728*α ≤ exp x) (he : exp (4*x) ≤ 432*α*(s+1)^2) :
    exp x ≤ s := by
  by_contra! h
  have hb : (s+1)^2 ≤ (2*exp x)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith [Real.one_le_exp_iff.mpr hx.le]
  have h1 := he.trans (mul_le_mul_of_nonneg_left hb (by positivity))
  have h2 : exp (4*x) ≤ exp (3*x) := calc
    _ ≤ 432*α*(2*exp x)^2 := h1
    _ = 1728*α*(exp x*exp x) := by ring
    _ ≤ exp x*(exp x*exp x) := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = exp (3*x) := by rw [← Real.exp_add,← Real.exp_add]; ring_nf
  linarith [Real.exp_le_exp.mp h2]

theorem growing (hc : 0 < c) (hK : 0 < K) (ha : a < 2/3) :
    ∀ᶠ n : ℝ in atTop, ∀ α s : ℝ, 1 ≤ α → α ≤ K*n^a → 0 ≤ s →
      exp (c*n/α^(3/2:ℝ)) ≤ 432*α*(s+1)^2 →
      exp (constant c K*n^nearDegree a) ≤ s := by
  have hp : 0 < constant c K := by unfold constant; positivity
  have hb : 0 < nearDegree a := by unfold nearDegree; linarith
  have hv := Rank.absorb hb hp (by positivity : 0 < 1728*K)
  filter_upwards [hv,eventually_ge_atTop (1:ℝ)] with n h hn
  intro α s hα hα' hs he
  have hn' : 0 < n := by linarith
  apply four _ (by positivity) (by linarith : 0 < α) hs
  · have hh := Real.rpow_le_rpow_of_exponent_le hn (by linarith : a ≤ 1)
    rw [Real.rpow_one] at hh
    exact le_trans (by linarith [mul_le_mul_of_nonneg_left hh hK.le]) h
  · exact (Real.exp_le_exp.mpr (exponent hc hK hn hα hα')).trans he

theorem Tradeoff.lower (hc : 0 < c) (hK : 0 < K) (ha : a < 2/3) :
    ∃ c' : ℝ, 0 < c' ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ M : Matroid (Fin N), Tradeoff c N M →
      ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (α : ℝ),
        1 ≤ α → α ≤ K*(N:ℝ)^a →
        (MinLP M P R α → exp (c'*(N:ℝ)^nearDegree a) ≤ Fintype.card R) ∧
        (MinSDP M P R α → exp (c'*(N:ℝ)^nearDegree a) ≤ Fintype.card R) := by
  obtain ⟨n,hn⟩ := eventually_atTop.1 (growing hc hK ha)
  obtain ⟨N₀,h₀⟩ := exists_nat_gt n
  refine ⟨constant c K,by unfold constant; positivity,N₀,?_⟩
  intro N hN M H P R _ _ _ α hα hα'
  have ht := hn N (h₀.le.trans (by exact_mod_cast hN)) α (Fintype.card R) hα hα'
    (by positivity)
  obtain ⟨hL,hS⟩ := H P R α hα
  exact ⟨fun L => ht (hL L),fun S => ht (hS S)⟩

end FixedHost.Rank.SplitMatroid
