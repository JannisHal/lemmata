module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Evaluation
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Geometrically spaced code lengths are enough. Level t has D^t
units and B = D-1 positions per unit. The floor in the cap allows
the arithmetic to work without a parity assumption on D.
-/
namespace Tower
variable {D B h N v : ℕ} {b α β : ℝ}

def step (B h : ℕ) := B*2^h
def unitRate (D B h : ℕ) : ℝ := ((D * step B h : ℕ) : ℝ)⁻¹
def height (B v : ℕ) := B*v/2 + 3*v
def reserve (B : ℕ) (b : ℝ) : ℝ := 1 - b*(1/2+3/B)

lemma unitRate_pos (hD : 1 < D) (hB : 0 < B) (h : ℕ) : 0 < unitRate D B h := by
  have : 0 < D := by omega
  unfold unitRate step
  positivity

lemma grid (hD : 1 < D) (hB : 0 < B) (hN : D*step B h ≤ N) :
    ∃ t, 0 < t ∧ unitRate D B h*N ≤ (D^t:ℕ) ∧
      Nonempty (Grid (B*D^t) h ↪ Fin N) := by
  have hs : 0 < step B h := by unfold step; positivity
  have hh : D ≤ N/step B h := (Nat.le_div_iff_mul_le hs).mpr hN
  let t := Nat.log D (N/step B h)
  refine ⟨t,Nat.log_pos hD hh,?_,?_⟩
  · have hn : N < D^(t+1) * step B h :=
      (Nat.div_lt_iff_lt_mul hs).mp (Nat.lt_pow_succ_log_self hD _)
    have hd : 0 < D := by omega
    rw [unitRate,inv_mul_le_iff₀ (by positivity)]
    norm_cast
    rw [show D*step B h*D^t = D^(t+1)*step B h by ring]
    exact hn.le
  · apply Function.Embedding.nonempty_of_card_le
    simp only [Grid,Cube,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool]
    rw [show B*D^t*2^h = D^t*step B h by unfold step; ring]
    exact (Nat.le_div_iff_mul_le hs).mp (Nat.pow_log_le_self _ (by omega))

lemma cost (hB : 0 < B) (ha : 0 ≤ α) (hab : α ≤ b) (v : ℕ) :
    α*height B v ≤ (1-reserve B b)*(B*v:ℕ) := by
  have hb := ha.trans hab
  have hh : (↑(B*v/2 : ℕ) : ℝ)*2 ≤ (B:ℝ)*v := by
    rw [mul_comm]
    exact_mod_cast Nat.mul_div_le (B*v) 2
  rw [height,Nat.cast_add,Nat.cast_mul (m := 3),Nat.cast_ofNat]
  calc
    _ ≤ b*((↑(B*v/2 : ℕ):ℝ) + 3*v) :=
      mul_le_mul_of_nonneg_right hab (by positivity)
    _ ≤ b*((B:ℝ)*v/2 + 3*v) := mul_le_mul_of_nonneg_left (by linarith) hb
    _ = _ := by
      unfold reserve
      rw [Nat.cast_mul]
      field_simp
      ring

end Tower

end FixedHost.Rank.SplitMatroid
