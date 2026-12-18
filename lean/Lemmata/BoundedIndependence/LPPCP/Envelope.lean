module

public import Lemmata.BoundedIndependence.LPPCP.Resolvent

/-! Pointwise Euclidean norm bounds on one layer of the resolvent. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Real
namespace LPPCP
variable {k m : ℕ} {u : Cube m → ℝ} {a s θ : ℝ}

/-- The integrable envelope after using `s²` as the resolvent parameter. -/
def envelope (s : ℝ) := if s ≤ 1 then s^(-(1/2):ℝ) else s^(-2:ℝ)
lemma envelope_pos (hs : 0 < s) : 0 < envelope s := by unfold envelope; split <;> positivity

private lemma scaled_block (hs : 0 < s) (ha : 0 ≤ a) (ha' : a ≤ 1/2) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 1) :
    let v := if s ≤ 1 then s^(4*a) else 1
    let H := if s ≤ 1 then 1 else (s^(-2:ℝ))^2
    v*(y^(1-a))^2 ≤ H*(s^2+y)^2 := by
  dsimp only
  split
  · have he : s^(4*a) = ((s^2)^a)^2 := by
      rw [← rpow_mul_natCast (by positivity : 0 ≤ s^2), ← rpow_natCast_mul hs.le]
      push_cast; congr 1; ring
    have hb : (s^2)^a * y^(1-a) ≤ s^2+y := by
      have hp : 0 < s^2+y := by positivity
      calc
        _ ≤ (s^2+y)^a * (s^2+y)^(1-a) := by gcongr <;> nlinarith
        _ = _ := by rw [← rpow_add hp, show a+(1-a) = 1 by ring, rpow_one]
    rw [he, ← mul_pow, one_mul]; exact pow_le_pow_left₀ (by positivity) hb _
  · have he : s^(-2:ℝ) = (s^2)⁻¹ := by rw [rpow_neg hs.le, rpow_two]
    rw [he, one_mul, ← mul_pow]
    apply pow_le_pow_left₀ (by positivity)
    apply le_trans (rpow_le_one hy hy' (by linarith : 0 ≤ 1-a))
    rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]; linarith

private lemma extract_layer {d H : ℝ} (hd : 0 ≤ d) (hk : 0 < k) (f : Cube m → ℝ) (x : Cube m)
    (h : ∑ S ∈ (levels m k).erase ∅, massAt d f x S ≤ H) :
    d^k * (∑ S ∈ powersetCard k (univ : Mask m), diff S f x ^ 2) ≤ H := by
  rw [mul_sum]; apply le_trans _ h
  have sub : powersetCard k (univ : Mask m) ⊆ (levels m k).erase ∅ := by
    intro S hS; have he := (mem_powersetCard.mp hS).2
    exact mem_erase.mpr ⟨nonempty_iff_ne_empty.mp (card_pos.mp (he.symm ▸ hk)), mem_levels.mpr he.le⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => massAt_nn hd f x _))
  apply sum_le_sum; intro S hS; rw [massAt, (mem_powersetCard.mp hS).2]

def blockScale (k : ℕ) (θ : ℝ) : ℝ := 16*k/(1-θ)

theorem resolvent_layer (hk : 0 < k) (hs : 0 < s) (hθ : 0 ≤ θ) (hθ' : θ < 1)
    {h : Cube m → ℝ} (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) (x : Cube m) :
    ∑ S ∈ powersetCard k (univ : Mask m), diff S (resolvent s (noise θ h)) x ^ 2 ≤
      (blockScale k θ ^ k * envelope s)^2 := by
  let p := 1/(2*(k:ℝ))
  let a := 1/(4*(k:ℝ))
  let q := a/16*(1-θ)^2
  let v := if s ≤ 1 then s^(4*a) else 1
  let H := if s ≤ 1 then 1 else (s^(-2:ℝ))^2
  let d := p*q*(v/2)
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hp : 0 < p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hkp : k*p ≤ 1/2 := by unfold p; field_simp; norm_num
  have hq : 0 < q := by unfold q a; have := sub_pos.mpr hθ'; positivity
  have hv : 0 < v := by unfold v; split <;> positivity
  have hv' : v ≤ 1 := by unfold v; split <;> [exact rpow_le_one hs.le ‹s ≤ 1› (by positivity); rfl]
  have hH : H ≤ 1 := by
    unfold H; split
    · rfl
    · exact pow_le_one₀ (by positivity) (rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num))
  have hu := noise_bounds hθ hθ'.le hh
  have hb (y) : v * ∑ B, massAt q (noise θ h) y B ≤ H*(s^2+noise θ h y)^2 :=
    (mul_le_mul_of_nonneg_left (block_energy ha ha' hθ hθ'.le hh y) hv.le).trans
      (scaled_block hs ha ha' (hu y).1 (hu y).2)
  have hd : 0 < d := by unfold d; positivity
  have he := extract_layer hd.le hk (resolvent s (noise θ h)) x
    (resolvent_energy hs (fun y => (hu y).1) hp hp' hkp hq.le hv.le hv' hH hb x)
  have hscale : d * blockScale k θ ^ 2 = v := by
    have : 0 < 1-θ := by linarith
    unfold d p q a blockScale; field_simp; ring
  have heq : v^k * (envelope s)^2 = H := by
    unfold v H envelope
    split
    · rw [← rpow_mul_natCast hs.le, ← rpow_mul_natCast hs.le, ← rpow_add hs]
      rw [show 4*a*(k:ℝ) + -(1/2)*(↑(2:ℕ):ℝ) = 0 by unfold a; push_cast; field_simp; ring, rpow_zero]
    · rw [one_pow, one_mul]
  apply le_of_mul_le_mul_left _ (pow_pos hd k)
  apply he.trans_eq
  rw [mul_pow (blockScale k θ ^ k), ← pow_mul, Nat.mul_comm k, pow_mul, ← mul_assoc, ← mul_pow, hscale, heq]
end LPPCP
