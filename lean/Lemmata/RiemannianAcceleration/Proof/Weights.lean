module

public import Lemmata.RiemannianAcceleration.Defs

@[expose] public section

/-! # The real parameters and the scalar Lyapunov recursion -/

namespace Lemmata.RiemannianAcceleration

open Lemmata.Riemannian

/-- The parameter `ξ` is at least one, and is at most `8 ζ_D - 3` with the paper's choice. -/
theorem riemacon_penalty_bounds (κ : ℝ) {D : ℝ} (hD : 0 ≤ D) :
    1 ≤ riemaconPenalty κ D ∧ riemaconPenalty κ D ≤ 8 * zeta κ D - 3 := by
  have h1 := one_le_zeta κ (show 0 ≤ 2 * D by positivity)
  have h2 := zeta_mul_le κ (show (1 : ℝ) ≤ 2 by norm_num) hD
  unfold riemaconPenalty
  exact ⟨by linarith only [h1], by linarith only [h2]⟩

theorem riemaconMass_pos {γ ξ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ) (n : ℕ) :
    0 < riemaconMass γ ξ n := by unfold riemaconMass; positivity

theorem riemaconWeight_pos {γ ξ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ) (n : ℕ) :
    0 < riemaconWeight γ ξ n := by unfold riemaconWeight; positivity

/-- The approach parameter of the second change of base is always below its budget. -/
theorem riemaconRatio_le {γ ξ : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ) (n : ℕ) :
    ξ * γ / riemaconWeight γ ξ n ≤ 5 / 64 := by
  rw [div_le_iff₀ (riemaconWeight_pos hγ hξ n)]
  unfold riemaconWeight
  have h : 0 ≤ γ * (n : ℝ) := by positivity
  nlinarith only [h]

theorem riemaconDelta_pos (n : ℕ) : 0 < riemaconDelta n := by unfold riemaconDelta; positivity

theorem riemaconDelta_le_one (n : ℕ) : riemaconDelta n ≤ 1 := by
  unfold riemaconDelta
  rw [div_le_one (by positivity)]
  have hn := Nat.cast_nonneg (α := ℝ) n
  nlinarith only [hn, sq_nonneg (n : ℝ)]

theorem riemaconMass_succ {γ ξ : ℝ} (hξ : ξ ≠ 0) (k : ℕ) :
    riemaconMass γ ξ (k + 1) = riemaconMass γ ξ k + riemaconWeight γ ξ (k + 1) / ξ := by
  simp only [riemaconMass, riemaconWeight, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

/-- **Lemma 7.** Both inequalities follow by expanding to polynomials with nonnegative
coefficients; no asymptotic replacement of `a` or `A` is needed. -/
theorem riemacon_weights {γ ξ : ℝ} (hξ : 0 < ξ) (n : ℕ) :
    (let a := riemaconWeight γ ξ (n + 1)
    let A := riemaconMass γ ξ n
    3 * γ / 4 * (ξ * A + ξ * a) ≤ a ^ 2 ∧
      a ^ 2 ≤ 8 * γ / 9 * (ξ * A + a)) := by
  let k := (n : ℝ) + 1
  have hk : 0 ≤ k := by dsimp [k]; positivity
  change 3 * γ / 4 * (ξ * riemaconMass γ ξ n + ξ * riemaconWeight γ ξ (n + 1)) ≤
      riemaconWeight γ ξ (n + 1) ^ 2 ∧
    riemaconWeight γ ξ (n + 1) ^ 2 ≤
      8 * γ / 9 * (ξ * riemaconMass γ ξ n + riemaconWeight γ ξ (n + 1))
  have al : riemaconWeight γ ξ (n + 1) = 2 * γ * (k + 32 * ξ) / 5 := by
    simp [riemaconWeight, k]
  have mass : ξ * riemaconMass γ ξ n = γ / 5 * ((k - 1) * (k + 64 * ξ) + 1000 * ξ ^ 2) := by
    unfold riemaconMass k
    field_simp
    ring
  rw [al, mass]
  have lower : (2 * γ * (k + 32 * ξ) / 5) ^ 2 -
      3 * γ / 4 * (γ / 5 * ((k - 1) * (k + 64 * ξ) + 1000 * ξ ^ 2) +
        ξ * (2 * γ * (k + 32 * ξ) / 5)) =
        γ ^ 2 / 100 * (k ^ 2 + 34 * k * ξ + 15 * k + 424 * ξ ^ 2 + 960 * ξ) := by ring
  have upper : 8 * γ / 9 * (γ / 5 * ((k - 1) * (k + 64 * ξ) + 1000 * ξ ^ 2) +
      2 * γ * (k + 32 * ξ) / 5) - (2 * γ * (k + 32 * ξ) / 5) ^ 2 =
        γ ^ 2 / 225 * (4 * k ^ 2 + 40 * k + 256 * k * ξ + 3136 * ξ ^ 2) := by ring
  constructor
  · apply sub_nonneg.mp
    rw [lower]
    positivity
  · apply sub_nonneg.mp
    rw [upper]
    positivity

/-- The product factor in the Lyapunov estimate, proved as a recursion. -/
theorem riemacon_potential_bound {P : ℕ → ℝ}
    (hstep : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2) ^ 2) * P (n + 1) ≤ P n) (n : ℕ) :
    P n ≤ 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) * P 0 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hd : 0 < 1 - 1 / ((n : ℝ) + 2) ^ 2 := by
      apply sub_pos.mpr
      rw [div_lt_one (by positivity)]
      nlinarith
    have he : (1 - 1 / ((n : ℝ) + 2) ^ 2) * (2 * ((n : ℝ) + 2) / ((n : ℝ) + 3)) =
        2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
      field_simp
      ring
    have h := (hstep n).trans ih
    rw [← he, mul_assoc] at h
    have hl := le_of_mul_le_mul_left h hd
    push_cast
    convert hl using 2
    ring

/-- The explicit rate follows once a nonnegative dual energy and the one-round potential
inequality have been proved. `P₀ ≤ 104 ξ R²` is the bound obtained from the warm start below. -/
theorem riemacon_rate_of_potential {γ ξ R : ℝ} (hγ : 0 < γ) (hξ : 0 < ξ)
    {P gap : ℕ → ℝ} (h0 : P 0 ≤ 104 * ξ * R ^ 2)
    (hstep : ∀ n : ℕ, (1 - 1 / ((n : ℝ) + 2) ^ 2) * P (n + 1) ≤ P n)
    (hgap : ∀ n, riemaconMass γ ξ n * gap n ≤ P n) {n : ℕ} (hn : 0 < n) :
    gap n ≤ 1040 * ξ ^ 2 * R ^ 2 / (γ * (n : ℝ) ^ 2) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have B_nonneg : 0 ≤ 104 * ξ * R ^ 2 := by positivity
  have factor : 2 * ((n : ℝ) + 1) / ((n : ℝ) + 2) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hP := (riemacon_potential_bound hstep n).trans
    (mul_le_mul_of_nonneg_left h0 (by positivity))
  have hP' : P n ≤ 2 * (104 * ξ * R ^ 2) :=
    hP.trans (mul_le_mul_of_nonneg_right factor B_nonneg)
  by_cases hg : 0 ≤ gap n
  · have hnum : (n : ℝ) ^ 2 ≤ (n : ℝ) * ((n : ℝ) + 1 + 64 * ξ) := by
      rw [pow_two]
      gcongr
      linarith
    have hmass : γ * ((n : ℝ) ^ 2 / (5 * ξ)) ≤ riemaconMass γ ξ n := by
      unfold riemaconMass
      exact mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hnum (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))) hγ.le
    have h := (mul_le_mul_of_nonneg_right hmass hg).trans ((hgap n).trans hP')
    have hb : 0 < γ * ((n : ℝ) ^ 2 / (5 * ξ)) := by positivity
    have he : 2 * (104 * ξ * R ^ 2) / (γ * ((n : ℝ) ^ 2 / (5 * ξ))) =
        1040 * ξ ^ 2 * R ^ 2 / (γ * (n : ℝ) ^ 2) := by field_simp; ring
    rwa [mul_comm _ (gap n), ← le_div_iff₀ hb, he] at h
  · exact (not_le.mp hg).le.trans (by positivity)

/-- Upper bound on the initial potential from the two warm-start estimates, for `ξ ≥ 1`. -/
theorem riemacon_initial_potential {γ ξ R gap d : ℝ} (hγ : 0 < γ) (hξ : 1 ≤ ξ)
    (hg : gap ≤ 20 * R ^ 2 / (39 * γ)) (hd : d ^ 2 ≤ 2 * R ^ 2) :
    riemaconMass γ ξ 0 * gap + d ^ 2 / 2 ≤ 104 * ξ * R ^ 2 := by
  have hξ0 : 0 ≤ ξ := zero_le_one.trans hξ
  simp only [riemaconMass, Nat.cast_zero, zero_mul, zero_div, zero_add]
  have h := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ γ * (200 * ξ))
  have he : γ * (200 * ξ) * (20 * R ^ 2 / (39 * γ)) = (4000 / 39) * ξ * R ^ 2 := by
    field_simp
    ring
  rw [he] at h
  have hR := mul_le_mul_of_nonneg_right hξ (sq_nonneg R)
  nlinarith only [h, hd, hR, mul_nonneg hξ0 (sq_nonneg R)]


end Lemmata.RiemannianAcceleration
