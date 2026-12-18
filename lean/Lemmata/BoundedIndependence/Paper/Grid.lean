module

public import Lemmata.BoundedIndependence.LPPCP.Frontier.Grid
public import Mathlib

/-!
# Lemma 6.4 of the companion paper (one-sided grid)

An affine form `G(v) = b + Σ_j a_j v_j` with `|a_j| ≤ A_j` and `|b| + Σ_j A_j ≤ 1` is realized,
up to a one-sided error, by an unweighted list of `4Q` slots: `2⌈Q A_j⌉` slots for feature `j`
and constant slots for the rest. At every sign vector the failure fraction is `(2 + G'(v))/4`,
where `G'` has the rounded coefficients `a'_j = ⌊Q a_j⌋/Q` and `b' = (⌊Q b⌋ - p)/Q`; the error
`G - G'` lies in `[0, (2p+1)/Q]` and, on common feature columns, has nonnegative rank at most
`p + 1`. The multiplicities `⌈Q A_j⌉` depend only on the bounds `A_j`.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset LPPCP LPPCP.Frontier

namespace Paper

variable {p Q : ℕ} {X Y : Type}

/-- The form with the rounded coefficients `a'_j = ⌊Q a_j⌋/Q` and `b' = (⌊Q b⌋ - p)/Q`. -/
def primed (f : Form p) (Q : ℕ) (v : Cube p) : ℝ :=
  (((⌊(Q:ℝ) * f.b⌋ : ℤ) : ℝ) - p) / Q + ∑ j, (((⌊(Q:ℝ) * f.a j⌋ : ℤ) : ℝ) / Q) * bit (v j)

lemma pos_sub_mult (f : Form p) (j : Fin p) :
    (f.pos Q j : ℝ) - f.mult Q j = ((⌊(Q:ℝ) * f.a j⌋ : ℤ) : ℝ) := by
  have hw := abs_le.mp (f.width (Q := Q) j)
  have he : 0 ≤ (Q:ℝ) * f.a j + f.mult Q j := by linarith
  have h1 : ((f.pos Q j : ℕ) : ℤ) = ⌊(Q:ℝ) * f.a j + (f.mult Q j : ℝ)⌋ := by
    unfold Form.pos
    exact Int.natCast_floor_eq_floor he
  have h2 : ⌊(Q:ℝ) * f.a j + (f.mult Q j : ℝ)⌋ = ⌊(Q:ℝ) * f.a j⌋ + (f.mult Q j : ℤ) := by
    exact_mod_cast Int.floor_add_natCast ((Q:ℝ) * f.a j) (f.mult Q j)
  have h3 : ((f.pos Q j : ℕ) : ℝ) = ((⌊(Q:ℝ) * f.a j⌋ : ℤ) : ℝ) + (f.mult Q j : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) (h1.trans h2)
    push_cast at this
    exact this
  linarith

lemma base_eq (hq : 2*p+1 ≤ Q) (f : Form p) :
    (f.base Q : ℝ) = 2*Q + ((⌊(Q:ℝ) * f.b⌋ : ℤ) : ℝ) - p - ∑ j, (f.mult Q j : ℝ) := by
  -- `⌊Q (2 + b)⌋₊ = 2Q + ⌊Q b⌋` and the subtraction in `base` does not truncate
  have hm := f.mass (Q := Q)
  have hp : 2*(p:ℝ)+1 ≤ Q := by exact_mod_cast hq
  have hb := mul_le_mul_of_nonneg_left (neg_le_abs f.b) (Nat.cast_nonneg (α := ℝ) Q)
  have hsum : (0:ℝ) ≤ ∑ j, (f.mult Q j : ℝ) := by positivity
  have hlow : 0 ≤ (Q:ℝ) * (2 + f.b) := by nlinarith [Nat.cast_nonneg (α := ℝ) p]
  have hfl : ((⌊(Q:ℝ) * (2 + f.b)⌋₊ : ℕ) : ℤ) = 2*(Q:ℤ) + ⌊(Q:ℝ) * f.b⌋ := by
    rw [Int.natCast_floor_eq_floor hlow]
    have : (Q:ℝ) * (2 + f.b) = (Q:ℝ) * f.b + ((2*Q : ℕ) : ℝ) := by push_cast; ring
    rw [this, Int.floor_add_natCast]
    push_cast; ring
  have hflR : ((⌊(Q:ℝ) * (2 + f.b)⌋₊ : ℕ) : ℝ) = 2*Q + ((⌊(Q:ℝ) * f.b⌋ : ℤ) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hfl
    push_cast at this
    exact this
  -- the accounting inequality `Σ mult + p ≤ ⌊Q (2+b)⌋₊`
  have hle : p + ∑ j, f.mult Q j ≤ ⌊(Q:ℝ) * (2 + f.b)⌋₊ := by
    apply Nat.le_floor
    push_cast
    rw [← Nat.cast_sum] at hm
    have : ((∑ j, f.mult Q j : ℕ) : ℝ) = ∑ j, (f.mult Q j : ℝ) := by push_cast; rfl
    nlinarith [hm, hb]
  unfold Form.base
  rw [Nat.sub_sub, Nat.cast_sub hle]
  push_cast
  rw [hflR]
  ring

/-- **Lemma 6.4 of the companion paper (one-sided grid).** For `Q ≥ 2p+1`, the `4Q` slots
(`2⌈Q A_j⌉` for feature `j`, the rest constant) can be marked so that `asks` of each kind fail;
at every sign vector `v` the number of failing slots is `gain v`, whose fraction is
`(2 + G'(v))/4` for the rounded form `G' = primed`; `0 ≤ G(v) - G'(v) ≤ (2p+1)/Q`; and on
common feature columns `G - G'` has nonnegative rank at most `p+1`. -/
theorem one_sided_grid (hq : 2*p+1 ≤ Q) :
    (∀ f : Form p, (∑ i, f.capacity Q i) = 4*Q ∧ (∀ i, f.asks Q i ≤ f.capacity Q i) ∧
      ∀ v, (f.gain Q v : ℝ) / (4*Q) = (2 + primed f Q v) / 4 ∧
        0 ≤ f.value v - primed f Q v ∧ f.value v - primed f Q v ≤ (2*p+1)/Q) ∧
    ∀ (F : X → Form p) (s : Y → Cube p),
      RankLE (fun x y => (F x).value (s y) - primed (F x) Q (s y)) (p+1) := by
  have hQ : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  -- the failure count is `Q (2 + G')`
  have hgain (f : Form p) (v : Cube p) : (f.gain Q v : ℝ) = Q * (2 + primed f Q v) := by
    unfold Form.gain primed
    push_cast
    rw [base_eq hq f]
    simp only [f.vote_eq]
    have hx (j : Fin p) : (Q:ℝ) * f.a j - f.excess Q j = ((⌊(Q:ℝ) * f.a j⌋ : ℤ) : ℝ) := by
      rw [← pos_sub_mult f j]; unfold Form.excess; ring
    simp only [hx, sum_add_distrib, mul_add, mul_sum]
    field_simp
    ring
  -- the error `Q (G - G')` is `Q (2 + G) - gain`
  have herr (f : Form p) (v : Cube p) :
      f.value v - primed f Q v = ((Q:ℝ) * (2 + f.value v) - f.gain Q v) / Q := by
    rw [hgain]; field_simp; ring
  refine ⟨fun f => ⟨(f.accounting hq).1, (f.accounting hq).2.1, fun v => ⟨?_, ?_, ?_⟩⟩, ?_⟩
  · rw [hgain]; field_simp
  · rw [herr]
    apply div_nonneg _ hQ.le
    rw [f.difference]
    have hs := f.spare hq
    have he : 0 ≤ ∑ j, f.excess Q j * (1 + bit (v j)) := sum_nonneg fun j _ => by
      have := (f.rounds (Q := Q) j).2.1
      cases v j <;> norm_num [bit] <;> linarith
    linarith
  · rw [herr]
    exact div_le_div_of_nonneg_right (f.gap hq v) hQ.le
  · intro F s
    have h := (Form.correction hq F s).scale (inv_nonneg.mpr hQ.le)
    have heq : (fun x y => (F x).value (s y) - primed (F x) Q (s y)) =
        (fun x y => (Q:ℝ)⁻¹ * ((Q:ℝ) * (2 + (F x).value (s y)) - (F x).gain Q (s y))) := by
      funext x y; rw [herr]; ring
    rw [heq]
    exact h

end Paper

end Lemmata.BoundedIndependence
