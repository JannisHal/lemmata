module

public import Lemmata.BoundedIndependence.Method.Printed
public import Lemmata.BoundedIndependence.FixedHost.Rank.Family
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! **Theorem 4.3 of the main paper, printed form.** One fixed system of 3-XOR equations with a
far right-hand side, and exponential nonnegative and positive semidefinite ranks for every
subset `T` of the far set and every admissible shift. The system is a `GoodHost`: three parts,
`L` equations per variable, distinct equations, independence through `2d` with
`d ≥ density L * (L*n)`, a far set `D` with `|D| > δ L n`, and distance exactly `|T|` from the
image for every `T ⊆ D`. -/
noncomputable section
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open scoped BigOperators
open Real (exp log)
namespace Method

/-- `density L * (L*n) ≥ 1/2` once `n ≥ 1024 L^2`. -/
lemma density_mul_ge {L n : ℕ} (hL : 0 < L) (hn : 1024*L^2 ≤ n) :
    (1:ℝ)/2 ≤ density L * ((L*n : ℕ) : ℝ) := by
  unfold density
  have hn' : ((1024*L^2 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  push_cast at hn' ⊢
  rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
  nlinarith

theorem seed {δ : ℝ} (hδ' : δ < 1/2) {L : ℕ} (hL : 0 < L) (hdeg : 3 < (1/2 - δ)^2 * L) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 1024*L^2 ≤ n →
      ∃ (S : Fin (L*n) → Finset (Fin (3*n))) (D : Finset (Fin (L*n))),
        GoodHost L n (density L) δ S D ∧
        ∀ T ⊆ D, ∀ η : ℝ, 0 < η → η * ((L*n : ℕ) : ℝ) ≤ T.card →
          (∀ r : ℕ, nonnegRank (fun x y => gap η (translate S (word T) x) (evaluate S y) :
              Matrix (Cube (Fin (3*n))) (Cube (Fin (3*n))) ℝ) ≤ r →
            η * exp (c * ((L*n : ℕ) : ℝ) * η^(3/2:ℝ)) ≤ C * r) ∧
          (∀ r : ℕ, psdRank (fun x y => gap η (translate S (word T) x) (evaluate S y) :
              Matrix (Cube (Fin (3*n))) (Cube (Fin (3*n))) ℝ) ≤ r →
            η * exp (c * ((L*n : ℕ) : ℝ) * η^(3/2:ℝ)) ≤ C * r^2) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hsd⟩ := shifted_distance
  refine ⟨c₀ * density L, C₀, mul_pos hc₀ (density_pos hL), hC₀, fun n hn => ?_⟩
  obtain ⟨S, D, g⟩ := host_at_size hL (by linarith) hdeg hn
  refine ⟨S, D, g, fun T _ η hη hηT => ?_⟩
  obtain ⟨d, hd, hi⟩ := g.independent
  have hm : 0 < L*n := by have := g.large; omega
  have hm' : (0:ℝ) < ((L*n : ℕ) : ℝ) := by exact_mod_cast hm
  have hd1 : 1 ≤ d := by
    have h := (density_mul_ge hL hn).trans hd
    by_contra h0
    have : d = 0 := by omega
    rw [this] at h; norm_num at h
  have : Nonempty (Fin (L*n)) := ⟨⟨0, hm⟩⟩
  have hT : (T.card : ℝ) ≤ ((L*n : ℕ) : ℝ) := by
    have := card_le_univ T; rw [Fintype.card_fin] at this; exact_mod_cast this
  have hη1 : η ≤ 1 := by
    by_contra h
    have h' : 1 < η := lt_of_not_ge h
    nlinarith
  obtain ⟨hlp, hpsd⟩ := hsd (translate S (word T)) (evaluate S) d hd1
    (translate_uniform hi _) (evaluate_uniform hi) η hη hη1
  have hexp : c₀ * density L * ((L*n : ℕ) : ℝ) * η^(3/2:ℝ) ≤ c₀ * d * η^(3/2:ℝ) := by
    have hp : 0 ≤ η^(3/2:ℝ) := by positivity
    have := mul_le_mul_of_nonneg_left hd hc₀.le
    calc c₀ * density L * ((L*n : ℕ) : ℝ) * η^(3/2:ℝ)
        = (c₀ * (density L * ((L*n : ℕ) : ℝ))) * η^(3/2:ℝ) := by ring
      _ ≤ (c₀ * d) * η^(3/2:ℝ) := mul_le_mul_of_nonneg_right this hp
  refine ⟨fun r hr => le_trans ?_ (hlp r hr), fun r hr => le_trans ?_ (hpsd r hr)⟩ <;>
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) hη.le

end Method
