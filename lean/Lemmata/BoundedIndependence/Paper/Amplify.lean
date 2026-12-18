module

public import Lemmata.BoundedIndependence.Paper.Circuit
public import Mathlib

/-!
# Theorem 4.1 of the companion paper as printed

The amplifier for circuit languages (`Paper.amplify_circuit`) with the two further assertions of
the printed theorem: the remainder has nonnegative rank `O_ρ(m² log(m+1))`, with the explicit
constant `12 + 384/γ⁴` for `γ = (1-ρ)/8`, and the same system, encoding and remainder work when
`ρδ` and `u` are multiplied by a common factor `0 < a ≤ 1`.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset

namespace Paper
open LPPCP

/-- The sampled parity checks cost `O(m² log(m+1))`. -/
lemma cost_sq_log {m : ℕ} {γ : ℝ} (hm : 0 < m) (hg : 0 < γ) (B : System m (sampleSize m γ)) :
    (cost B : ℝ) ≤ (12 + 384/γ^4) * (m:ℝ)^2 * Real.log (m+1) := by
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hc : (cost B : ℝ) ≤ 2*m + 4*((sampleSize m γ : ℝ)*m) := by exact_mod_cast cost_le B
  have hlm := Real.log_nonneg hm1
  have hS : (sampleSize m γ : ℝ) ≤ 32*(m:ℝ)*(1+Real.log m)/γ^4 + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  have hl2 : (1:ℝ)/2 ≤ Real.log (m+1) := by
    have h2 : Real.log 2 ≤ Real.log (m+1) := Real.log_le_log (by norm_num) (by linarith)
    linarith [Real.log_two_gt_d9]
  have hlog : Real.log m ≤ Real.log (m+1) := Real.log_le_log (by linarith) (by linarith)
  have hg4 : 0 < γ^4 := by positivity
  -- `6m ≤ 12 m² log(m+1)` and `128 m² (1 + log m)/γ⁴ ≤ 384 m² log(m+1)/γ⁴`
  set Z := 32*(m:ℝ)^2*(1+Real.log m)/γ^4 with hZ
  have h1 : 6*(m:ℝ) ≤ 12*(m:ℝ)^2*Real.log (m+1) := by nlinarith
  have h2 : 4*Z ≤ 384/γ^4*(m:ℝ)^2*Real.log (m+1) := by
    have hm2 : 0 ≤ (m:ℝ)^2 := by positivity
    have : 128*(m:ℝ)^2*(1+Real.log m) ≤ 384*(m:ℝ)^2*Real.log (m+1) := by nlinarith
    calc 4*Z = 128*(m:ℝ)^2*(1+Real.log m)/γ^4 := by rw [hZ]; ring
      _ ≤ 384*(m:ℝ)^2*Real.log (m+1)/γ^4 := div_le_div_of_nonneg_right this hg4.le
      _ = 384/γ^4*(m:ℝ)^2*Real.log (m+1) := by ring
  have h3 : 2*(m:ℝ) + 4*((sampleSize m γ : ℝ)*m) ≤ 6*(m:ℝ) + 4*Z := by
    have := mul_le_mul_of_nonneg_right hS (by positivity : (0:ℝ) ≤ m)
    have e : (32*(m:ℝ)*(1+Real.log m)/γ^4 + 1) * m = Z + m := by
      rw [hZ]; field_simp
    rw [e] at this
    linarith
  calc (cost B : ℝ) ≤ 2*m + 4*((sampleSize m γ : ℝ)*m) := hc
    _ ≤ 6*(m:ℝ) + 4*Z := h3
    _ ≤ 12*(m:ℝ)^2*Real.log (m+1) + 384/γ^4*(m:ℝ)^2*Real.log (m+1) := add_le_add h1 h2
    _ = (12 + 384/γ^4) * (m:ℝ)^2 * Real.log (m+1) := by ring

namespace Reduction
variable {X Y : Type} {m : ℕ} {u : X → Cube m} {v : Y → Cube m} {η : ℝ} {M K d t : ℕ} {c h : ℝ}

/-- The identity survives multiplying the shift `η` and the certificate `c` by `0 < a ≤ 1`. -/
lemma scaled (Q : LPPCP.Reduction u v η M K d t c h) (a : ℝ) (x : X) (y : Y) :
    Q.α * slack u v (a*η) x y =
      ((K+1:ℝ) / mix 1 d) * output 1 d Q.C (eval Q.B ∘ u) (a*c) x (Q.E y) +
        residual Q.B Q.α (LPPCP.xor (u x) (v y)) := by
  have hid := Q.identity x y
  have hcal := Q.calibrated
  have hmix : 0 < mix 1 d := by unfold mix; positivity
  have hK : (0:ℝ) < K+1 := by positivity
  have e (V z : ℝ) : ((K+1:ℝ) / mix 1 d) * (V - mix 1 d * z / (K+1:ℝ)) =
      ((K+1:ℝ) / mix 1 d) * V - z := by
    field_simp
  unfold slack at hid ⊢
  unfold output at hid ⊢
  rw [e] at hid ⊢
  linear_combination hid + (1 - a) * hcal
end Reduction

/-- **Theorem 4.1 of the companion paper, as printed.** Fix `0 < ρ < 1` and put
`γ = (1-ρ)/8`. There are constants `0 < u < v < 1` (`u = mix 1 d * c / (K+1)`,
`v = mix 1 d * h / (K+1)`) depending only on `ρ` such that for every size exponent `s` there is
`t` with the following property. Let `C` be a circuit with `m ≥ 1` input bits, `w` witness bits
and `G` gates, `w + G ≤ (m+1)^s`, accepting the language `W`; let the solution words `v y` lie in
`W`, and let the words `u x` satisfy `ham(u x, z) ≥ δ m` for all `z ∈ W`, where `1 ≤ δ m ≤ m`.
Then there is a reduction (`LPPCP.Reduction`) to unweighted local equations of size polynomial in
`m` (the failure fraction is at least `v` everywhere, and
`λ(ham(u x, v y)/m - ρδ) = b (F_x(E y) - u) + R_xy`), whose remainder `R` has nonnegative rank at
most `(12 + 384/γ⁴) m² log(m+1)`, and whose system, encoding and remainder also satisfy the identity
with `ρδ` and `u` multiplied by any `0 < a ≤ 1`. -/
theorem amplification {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) :
    let γ := (1-ρ)/8
    ∃ (K d : ℕ) (c h : ℝ),
      0 < mix 1 d * c / (K+1:ℝ) ∧ mix 1 d * c / (K+1:ℝ) < mix 1 d * h / (K+1:ℝ) ∧
      mix 1 d * h / (K+1:ℝ) < 1 ∧ ∀ s : ℕ, ∃ t : ℕ,
      ∀ {X Y : Type} {m w G : ℕ} {δ : ℝ} (u : X → Cube m) (v : Y → Cube m)
        (C : Circuit m w G), 0 < m → w + G ≤ (m+1)^s → 1 ≤ δ*m → δ ≤ 1 →
        (∀ y, ∃ π, C.reject (v y) π = false) →
        (∀ x z π, C.reject z π = false → δ ≤ dist (u x) z / m) →
        ∃ Q : LPPCP.Reduction u v (ρ*δ) (sampleSize m γ) K d t c h,
          (cost Q.B : ℝ) ≤ (12 + 384/γ^4) * (m:ℝ)^2 * Real.log (m+1) ∧
          ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ x y,
            Q.α * slack u v (a*(ρ*δ)) x y =
              ((K+1:ℝ) / mix 1 d) * output 1 d Q.C (eval Q.B ∘ u) (a*c) x (Q.E y) +
                residual Q.B Q.α (LPPCP.xor (u x) (v y)) := by
  intro γ
  obtain ⟨K, d, c, h, h₁, h₂, h₃, H⟩ := amplify_circuit hρ hr
  refine ⟨K, d, c, h, h₁, h₂, h₃, fun s => ?_⟩
  obtain ⟨t, ht⟩ := H s
  refine ⟨t, fun u v C hm hs hδ hδ' hv hsep => ?_⟩
  obtain ⟨Q⟩ := ht u v C hm hs hδ hδ' hv hsep
  have hg : 0 < γ := by show 0 < (1-ρ)/8; linarith
  exact ⟨Q, cost_sq_log hm hg Q.B, fun a _ _ x y => Reduction.scaled Q a x y⟩

end Paper

end Lemmata.BoundedIndependence
