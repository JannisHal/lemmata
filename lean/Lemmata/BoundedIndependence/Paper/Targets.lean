module

public import Lemmata.BoundedIndependence.Paper.Exponent
public import Lemmata.BoundedIndependence.LPPCP.Applications.Sets
public import Mathlib

/-!
# Further targets of the amplified hosts (Theorem 10.1 of the companion paper)

The targets of `LPPCP.Conflict` (independent set, clique, vertex cover, frequency-two set cover,
pair hitting set and Max-3-SAT) are built on any amplified host. Here they are built on the hosts
of `Paper.shrinking_gap`, with exponent `41/44`.
-/

@[expose] public section

namespace Lemmata.BoundedIndependence
open Filter Finset
open scoped Classical

namespace Paper
open LPPCP LPPCP.Conflict Quadratic

/-- **Theorem 10.1 of the companion paper, exponent `41/44`.** For every `0 < ρ < 1` there are
amplifier constants `0 < u < v < 1` (`u = mix 1 d * c / (K+1)`, `v = mix 1 d * s / (K+1)`) and
fixed hosts on which common linear programs need `H = exp(κ m^(41/44))` inequalities, `m = L n`,
for: binary-weight independent set, clique and vertex cover (`Result`) and binary-weight
frequency-two set cover and pair hitting set (`Host.Sets`), at factor `1 + (v-u)/8`; and Max-3-SAT
on `8Q` clauses, unweighted and with binary weights on a fixed list (`Host.Clauses`), at factor
`(8-u)/(8-v)`. -/
theorem further_targets {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) :
    let γ := (1-ρ)/8
    ∃ (L K d t : ℕ) (c s κ : ℝ), 0 < L ∧ 0 < κ ∧
      0 < mix 1 d*c/(K+1:ℝ) ∧ mix 1 d*c/(K+1:ℝ) < mix 1 d*s/(K+1:ℝ) ∧
      mix 1 d*s/(K+1:ℝ) < 1 ∧ ∀ᶠ n : ℕ in atTop,
      let H := Real.exp (κ*((L*n:ℕ):ℝ)^(41/44:ℝ))
      ∃ (A : Amplified (3*n) (L*n) L (sampleSize (L*n) γ) K d t ρ c s H)
        (hM : 0 < sampleSize (L*n) γ),
        let D := targetHost A hM
        Result _ _ _ D (mix 1 d*c/(K+1:ℝ)) (mix 1 d*s/(K+1:ℝ)) H ∧
        D.Clauses (mix 1 d*c/(K+1:ℝ)) (mix 1 d*s/(K+1:ℝ)) H ∧
        D.Sets (mix 1 d*c/(K+1:ℝ)) (mix 1 d*s/(K+1:ℝ)) H := by
  intro γ
  have hg : 0 < γ := by unfold γ; linarith
  obtain ⟨L, K, d, t, c, s, κ, κ', hL, hκ, _hκ', hc, hcs, hs, h⟩ := shrinking_gap hρ hr
  refine ⟨L, K, d, t, c, s, κ, hL, hκ, hc, hcs, hs, ?_⟩
  filter_upwards [h, eventually_ge_atTop 1] with n hn h₁
  obtain ⟨A, -, -⟩ := hn
  have hM : 0 < sampleSize (L*n) γ := sampleSize_pos (Nat.mul_pos hL h₁) hg
  have ha := application A hM hc hcs hs
  have hR := A.Q.tapes
  have : Nonempty (Checks (sampleSize (L*n) γ) K A.Q.R 1 d) :=
    Fintype.card_pos_iff.mp (by rw [checks_card]; positivity)
  refine ⟨A, hM, ha, Host.clauses _ ?_ (cost A hM) hcs hs, Host.sets _ ha⟩
  have he : Requires (output 1 d A.Q.C (eval A.Q.B ∘ rhs A.A A.b) c)
      (Real.exp (κ*((L*n:ℕ):ℝ)^(41/44:ℝ))) := fun _ _ _ _ _ => A.hard
  refine Bases.RS.rescale he assignment (by norm_num : (0:ℝ) < 1) ?_
  intro x w; rw [one_mul]; unfold targetHost output; rw [compiled_eq]

end Paper

end Lemmata.BoundedIndependence
