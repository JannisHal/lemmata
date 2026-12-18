module

public import Lemmata.BoundedIndependence.Method.Seed
public import Mathlib

/-!
# Theorem 6.1 of the main paper with an absolute constant

`Method.seed` with the quantifiers in the printed order: the constant `C` (the paper's `c₂`) is
absolute, chosen before `L`, and the rate `c` (the paper's `c_L`) depends only on `L`, not on `δ`.
The proof is that of `Method.seed`.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open Real (exp log)

namespace Paper

/-- **Theorem 6.1 of the main paper.** There is an absolute constant `C > 0` and, for every
`L ≥ 1`, a constant `c > 0` such that for every `δ < 1/2` with `(1/2 - δ)² L > 3` and every
`n ≥ 1024 L²` there are a system `S` of `L n` equations on `3 n` variables as in Lemma 5.2
(a `GoodHost`: three parts, `L` equations per variable, distinct equations, independence
through `2d` with `d ≥ n/(2048 L²)`) and a set `D` of more than `δ L n` rows with distance exactly
`|T|` from the image for every `T ⊆ D`, such that for every `T ⊆ D` and `0 < η ≤ |T|/m` the shifted
matrix satisfies `η exp(c m η^{3/2}) ≤ C rank₊` and `≤ C (rank_psd)²`. -/
theorem seed_absolute :
    ∃ C : ℝ, 0 < C ∧ ∀ {L : ℕ}, 0 < L → ∃ c : ℝ, 0 < c ∧
      ∀ {δ : ℝ}, δ < 1/2 → 3 < (1/2 - δ)^2 * L → ∀ n : ℕ, 1024*L^2 ≤ n →
      ∃ (S : Fin (L*n) → Finset (Fin (3*n))) (D : Finset (Fin (L*n))),
        GoodHost L n (density L) δ S D ∧
        ∀ T ⊆ D, ∀ η : ℝ, 0 < η → η * ((L*n : ℕ) : ℝ) ≤ T.card →
          (∀ r : ℕ, nonnegRank (fun x y => gap η (translate S (word T) x) (evaluate S y) :
              Matrix (Cube (Fin (3*n))) (Cube (Fin (3*n))) ℝ) ≤ r →
            η * exp (c * ((L*n : ℕ) : ℝ) * η^(3/2:ℝ)) ≤ C * r) ∧
          (∀ r : ℕ, psdRank (fun x y => gap η (translate S (word T) x) (evaluate S y) :
              Matrix (Cube (Fin (3*n))) (Cube (Fin (3*n))) ℝ) ≤ r →
            η * exp (c * ((L*n : ℕ) : ℝ) * η^(3/2:ℝ)) ≤ C * r^2) := by
  obtain ⟨c₀, C₀, hc₀, hC₀, hsd⟩ := Method.shifted_distance
  refine ⟨C₀, hC₀, fun {L} hL => ⟨c₀ * density L, mul_pos hc₀ (density_pos hL),
    fun {δ} hδ' hdeg n hn => ?_⟩⟩
  obtain ⟨S, D, g⟩ := host_at_size hL (by linarith) hdeg hn
  refine ⟨S, D, g, fun T _ η hη hηT => ?_⟩
  obtain ⟨d, hd, hi⟩ := g.independent
  have hm : 0 < L*n := by have := g.large; omega
  have hm' : (0:ℝ) < ((L*n : ℕ) : ℝ) := by exact_mod_cast hm
  have hd1 : 1 ≤ d := by
    have h := (Method.density_mul_ge hL hn).trans hd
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

end Paper

end Lemmata.BoundedIndependence
