module

public import Lemmata.BoundedIndependence.Paper.Image
public import Lemmata.BoundedIndependence.LPPCP.Proximity.Parity
public import Mathlib

/-!
# Gap amplification for languages given by circuits (Theorem 4.1 of the companion paper)

The amplifier of `LPPCP` needs, for every sampled parity system `B`, a verifier for the image of
the solution words under `B`. For a language `W` given by a circuit, the image `B(W)` has one by
`Paper.image_pcpp`. Running the amplifier on all of `W`, rather than on the solution words alone,
uses the separation from `W`; the reduction for the solution words is its restriction.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Filter Finset

namespace Paper
open LPPCP

lemma le_sampleSize {m : ℕ} {γ : ℝ} (hm : 0 < m) (hg : 0 < γ) (hg' : γ ≤ 1) :
    m ≤ sampleSize m γ := by
  have hl := Real.log_nonneg (by exact_mod_cast hm : (1:ℝ) ≤ m)
  have h4 : γ^4 ≤ 1 := pow_le_one₀ hg.le hg'
  have hm' : (0:ℝ) ≤ m := by positivity
  have h : (m:ℝ) ≤ 32*(m:ℝ)*(1+Real.log m) / γ^4 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h4 hm']
  unfold sampleSize
  exact Nat.cast_le.mp (h.trans (Nat.le_ceil _))

/-- Verifiers for the parity images of a circuit language, at every proximity parameter. -/
theorem image_verifiers : ∀ ε : ℝ, 0 < ε → ∃ (ξ : ℝ) (K : ℕ), 0 < ξ ∧ ∀ s : ℕ, ∃ t : ℕ,
    ∀ {m w G M : ℕ}, 0 < M → 0 < m → m ≤ M → w + G ≤ (m+1)^s → ∀ C : Circuit m w G,
      Verifiers (fun z : {z : Cube m // ∃ π, C.reject z π = false} => z.val) M K t ε ξ := by
  obtain ⟨t₀, σ, hσ, h⟩ := image_pcpp
  obtain ⟨K, hK⟩ := Compiler.compile (by norm_num : 0 < 7)
  intro ε hε
  refine ⟨σ * min ε 1, K, by positivity, fun s => ⟨(s+3)*t₀, ?_⟩⟩
  intro m w G M hM hm hmM hs C B
  obtain ⟨p, R, T, hR, hsize, hc, hd⟩ := h hM hm C B
  choose Cc hCc using fun i => hK (T i)
  refine ⟨p, R, Cc, hR, ?_, ?_, ?_⟩
  · refine hsize.trans ?_
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    have h1 : (m+1)^s ≤ (M+1)^s := Nat.pow_le_pow_left (by omega) _
    have h2 : 1 ≤ M+1 := by omega
    have h3 : (M+1)^s * 1 ≤ (M+1)^s * (M+1)^3 := Nat.mul_le_mul_left _ (Nat.one_le_pow _ _ h2)
    have h4 : 4 ≤ (M+1)^2 := by nlinarith
    calc M+m+w+G+1 ≤ (M+1) + (M+1) + (M+1)^s := by omega
      _ ≤ (M+1)^s * (M+1) + (M+1)^s * (M+1) + (M+1)^s * (M+1) := by
          have := Nat.one_le_pow s (M+1) h2
          nlinarith
      _ = 3 * ((M+1)^s * (M+1)) := by ring
      _ ≤ (M+1)^2 * ((M+1)^s * (M+1)) := Nat.mul_le_mul_right _ (by omega)
      _ = (M+1)^(s+3) := by ring
  · rintro ⟨z, π₀, hz⟩
    obtain ⟨π, hπ⟩ := hc z π₀ hz
    exact ⟨π, by simp only [rejection, hCc, hπ, Function.comp]; simp [LPPCP.val]⟩
  · intro z' π hfar
    simp only [rejection, hCc]
    have hδ : ∀ z u, C.reject z u = false → min ε 1 ≤ dist z' (eval B z) / M := by
      intro z u hu
      exact (min_le_left _ _).trans (hfar ⟨z, u, hu⟩).le
    exact hd z' π (min ε 1) (min_le_right _ _) hδ

/-- Restrict a reduction to fewer columns. -/
def Reduction.comap {X Y Y' : Type} {m : ℕ} {u : X → Cube m} {v' : Y' → Cube m} {η : ℝ}
    {M K d t : ℕ} {c h : ℝ} (Q : Reduction u v' η M K d t c h) {v : Y → Cube m} (g : Y → Y')
    (hg : ∀ y, v' (g y) = v y) : Reduction u v η M K d t c h :=
  { Q with
    E := Q.E ∘ g
    identity := fun x y => by
      have := Q.identity x (g y)
      simp only [slack, hg] at this ⊢
      exact this
    loss := by
      have := Q.loss.restrict id g
      simp only [id, hg] at this
      exact this }

/-- **Theorem 4.1 of the companion paper.** Fix `0 < ρ < 1`. There are constants `0 < u < v < 1`
(`u = mix 1 d * c / (K+1)`, `v = mix 1 d * h / (K+1)`) depending only on `ρ` such that for every
size exponent `s` there is `t` with the following property. Let `C` be a circuit with `m ≥ 1`
input bits, `w` witness bits and `G` gates, `w + G ≤ (m+1)^s`, accepting the language `W`; let
the solution words `v y` lie in `W`, and let the words `u x` satisfy
`ham(u x, z) ≥ δ m` for all `z ∈ W`, where `1 ≤ δ m ≤ m`. Then there is a reduction
(`LPPCP.Reduction`) to unweighted local equations of size polynomial in `m`: the failure fraction
is at least `v` everywhere, and `λ(ham(u x, v y)/m - ρδ) = b (F_x(E y) - u) + R_xy` with a
remainder of polynomial nonnegative rank. -/
theorem amplify_circuit {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) :
    let γ := (1-ρ)/8
    ∃ (K d : ℕ) (c h : ℝ),
      0 < mix 1 d * c / (K+1:ℝ) ∧ mix 1 d * c / (K+1:ℝ) < mix 1 d * h / (K+1:ℝ) ∧
      mix 1 d * h / (K+1:ℝ) < 1 ∧ ∀ s : ℕ, ∃ t : ℕ,
      ∀ {X Y : Type} {m w G : ℕ} {δ : ℝ} (u : X → Cube m) (v : Y → Cube m)
        (C : Circuit m w G), 0 < m → w + G ≤ (m+1)^s → 1 ≤ δ*m → δ ≤ 1 →
        (∀ y, ∃ π, C.reject (v y) π = false) →
        (∀ x z π, C.reject z π = false → δ ≤ dist (u x) z / m) →
        Nonempty (Reduction u v (ρ*δ) (sampleSize m γ) K d t c h) := by
  intro γ
  have hg : 0 < γ := by unfold γ; linarith
  have hg' : γ ≤ 1/8 := by unfold γ; linarith
  let c := (1+γ)*γ*ρ
  let s := γ-2*γ^2
  let h := (c+s)/2
  have hc : 0 < c := by unfold c; positivity
  have hcs : c < s := by simpa [c, s, γ] using (parity_gap hρ hr one_pos).2.2.2.1
  have hs : s < 1 := by unfold s; nlinarith
  obtain ⟨ξ, K, hξ, hver⟩ := image_verifiers (s-h) (by unfold h; linarith)
  obtain ⟨d, hd⟩ := choose_mix (h := h) hξ
  obtain ⟨h₁, h₂, h₃⟩ := amplified_thresholds (d := d) (K := K) (by decide : 0 < 1) hc
    (by unfold h; linarith : c < h) (by unfold h; linarith)
  refine ⟨K, d, c, h, h₁, h₂, h₃, fun sz => ?_⟩
  obtain ⟨t, ht⟩ := hver sz
  refine ⟨t, ?_⟩
  intro X Y m w G δ u v C hm hsz hδ hδ' hv hsep
  let W := {z : Cube m // ∃ π, C.reject z π = false}
  let v' : W → Cube m := fun z => z.val
  have hsep' : ∀ x (z : W), δ ≤ dist (u x) (v' z) / m := by
    rintro x ⟨z, π, hz⟩; exact hsep x z π hz
  have hM := sampleSize_pos hm hg
  obtain ⟨Q⟩ := fixed_evaluation hm hρ hr hδ hδ' hsep' hd
    (ht hM hm (le_sampleSize hm hg (by linarith)) hsz C)
  exact ⟨Reduction.comap Q (fun y => ⟨v y, hv y⟩) (fun _ => rfl)⟩

end Paper

end Lemmata.BoundedIndependence
