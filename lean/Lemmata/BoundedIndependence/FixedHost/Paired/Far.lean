module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Mass
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
With m=10000n rows and at most n variable paths, even the best
description of a suitable target has cost greater than 0.2119m.
The power comparison is over natural numbers in the kernel.
-/

theorem cubic_power : (609934025 : ℕ)^1000 < 2^29185 := by decide +kernel

lemma exp_count {n p : ℕ} (hn : 0 < n) (hp : p ≤ n) :
    ((2:ℝ)^p)^3 * 609934025^(5000*n) < (2^(10000*n+3*(15000*n-2119*n)))^3 := by
  have hh : (609934025 : ℝ)^1000 ≤ 2^29185 := by exact_mod_cast cubic_power.le
  rw [← pow_mul,← pow_mul,show 5000*n = 1000*(5*n) by omega,pow_mul (609934025:ℝ)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) hh (5*n)) (by positivity)) ?_
  rw [← pow_mul,← pow_add]
  exact pow_lt_pow_right₀ (by norm_num) (by omega)

namespace Cubic
variable {J E X : Type} [Fintype E] [DecidableEq E] [Fintype J] [DecidableEq J]
  [Fintype X] [DecidableEq X] (G : Cubic J E X) (O : Order E)

theorem missing {n : ℕ} (hn : 0 < n) (hp : O.heads.card ≤ n)
    (hj : Fintype.card J = 10000*n) (he : Fintype.card E = 15000*n) :
    ∃ b, ∀ w, 2119*n < G.score O b w := by
  have hx : Fintype.card X = 5000*n := by
    have hh := Fintype.card_congr G.split
    rw [Fintype.card_prod,Fintype.card_bool] at hh
    omega
  by_contra h
  push Not at h
  have hh := G.entropy O (2119*n) h (by omega)
  rw [hj,he,hx] at hh
  exact (not_le_of_gt (exp_count hn hp)) hh

end Cubic

end FixedHost.Rank.Paired
