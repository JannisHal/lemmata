module

public import Lemmata.BoundedIndependence.FixedHost.PSD.TSP
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

/-! Bounds at all shifts for common affine positive semidefinite
formulations on the same hosts as in the LP theorem. -/

variable {I X Y R E : Type} [DecidableEq I] [Fintype I] [Nonempty I]
  [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
  [AddCommGroup E] [Module ℝ E] [Fintype R]

lemma ordinary {φ : X → Cube I} {ψ : Y → Cube I} {t : ℕ} {η : ℝ}
    (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (ht : 2 ≤ t)
    (P : AffineSDP (fun x y => gap η (φ x) (ψ y)) E R) :
    Fintype.card I ≤ (Fintype.card R)^2 := by
  let M := fun x y => gap η (φ x) (ψ y)
  let A := fun k : R × R => entry P.factor.left (some k.1) (some k.2)
  let B := fun k : R × R => entry P.factor.right (some k.1) (some k.2)
  let z := entry P.factor.left none none
  have he (x y) : M x y = z x * (1:ℝ) + ∑ k, A k x * B k y := by
    refine (P.factor.value x y).trans ?_
    have h : P.factor.right y = augment (P.pencil.eval (P.point y)) 1 := rfl
    simp [pair,Fintype.sum_option,A,B,entry,Fintype.sum_prod_type,h,augment,z]
  rw [sq,← Fintype.card_prod]
  refine diagonal_bound (fun i k => coeff φ (A k) {i}) (fun j k => coeff ψ (B k) {j})
    (c := (-1/2:ℝ) / Fintype.card I) (by have := Fintype.card_pos (α := I); positivity) ?_
  intro i j
  have h0 : Projection.entry φ ψ i j (fun x _ => z x * (1:ℝ)) = 0 := by
    rw [Projection.product _ _ _ _ z (fun _ => 1),Projection.one _ hψ ht,mul_zero]
  have hh : Projection.entry φ ψ i j M =
      Projection.entry φ ψ i j (fun x _ => z x * (1:ℝ)) +
        ∑ k, Projection.entry φ ψ i j (fun x y => A k x * B k y) := by
    simp only [Projection.entry,he,add_mul,sum_mul,expect_add_distrib,expect_sum_comm]
  rw [h0,zero_add] at hh
  simp_rw [Projection.product] at hh
  exact hh.symm.trans (Projection.distance i j hφ hψ ht η)

def sdpPrice (κ m η : ℝ) := exp ((Real.log m + scale κ * m * η^(3/2:ℝ)) / 16)

lemma price_fourth {κ m η r : ℝ} (hr : 0 ≤ r) (h : price κ m η ≤ r^4) :
    sdpPrice κ m η ≤ r := by
  apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le hr (by decide : 4 ≠ 0)).mp
  rw [← Real.exp_nat_mul]
  have he (z : ℝ) : ((4:ℕ):ℝ)*(z/16) = z/4 := by push_cast; ring
  rw [he]
  exact h

lemma power_margin {m r : ℝ} (hm : 72 ≤ m) (hr : 0 ≤ r) (h : m ≤ r^2) :
    m ≤ r^4 ∧ 108*(r+1)^2 ≤ 36*(r^4+1) := by
  have hr' : 8 ≤ r := by nlinarith
  have hs : 72*r^2 ≤ r^4 := by nlinarith [mul_le_mul_of_nonneg_right (hm.trans h) (sq_nonneg r)]
  constructor <;> nlinarith

section
variable {V : Type} [DecidableEq V] [Fintype V]

lemma coset_ordinary {S : I → Finset V} {b : Cube I} {t : ℕ} {η : ℝ} (hi : IndependentTo S t)
    (ht : 2 ≤ t) (P : AffineSDP (crossSlack S b η) E R) :
    Fintype.card I ≤ (Fintype.card R)^2 := by
  apply ordinary (E := E) (η := η) (translate_uniform hi b) (evaluate_uniform hi) ht
  simp only [cross_gap]
  exact P

def Hard (S : I → Finset V) (b : Cube I) (η B : ℝ) : Prop :=
  ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R],
    AffineSDP (crossSlack S b η) E R → B ≤ Fintype.card R

end

/-- Valid for every target, with no restriction on how fast the shift vanishes. -/
theorem universal_sdp {I V : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype V] [DecidableEq V] {S : I → Finset V} {d : ℕ} {κ η : ℝ}
    (hm : 72 ≤ Fintype.card I) (hκ : 0 < κ) (hd : κ*Fintype.card I ≤ (d:ℝ))
    (hi : IndependentTo S (2*d)) (hη : 0 ≤ η) (hη' : η ≤ 1) (b : Cube I) :
    Hard S b η (sdpPrice κ (Fintype.card I) η) := by
  intro E R _ _ _ P
  have hm' : 72 ≤ (Fintype.card I:ℝ) := by exact_mod_cast hm
  have hd' : 1 ≤ d := by
    have hp : (0:ℝ) < d := lt_of_lt_of_le (by have := Fintype.card_pos (α := I); positivity) hd
    exact_mod_cast hp
  have hr := coset_ordinary hi (by omega) P
  have hh := power_margin hm' (Nat.cast_nonneg (α := ℝ) (Fintype.card R)) (by exact_mod_cast hr)
  apply price_fourth (Nat.cast_nonneg _)
  apply absorb_small (η := η) hm' hh.1
  · intro h
    have hx := Real.rpow_le_self_of_le_one hη hη' (by norm_num : (1:ℝ) ≤ 3/2)
    calc
      _ ≤ 1 * Fintype.card I * η :=
        mul_le_mul (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)) hx
          (by positivity) (by positivity)
      _ ≤ 1 := by linarith
  · intro h
    have hp : 0 < η := hη.lt_of_ne (by rintro rfl; norm_num at h)
    refine le_trans ?_ ((single_sdp b hd' hi hp hη' P).trans hh.2)
    apply mul_le_mul_of_nonneg_left _ hη
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ rate*κ*Fintype.card I*η^(3/2:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _)
          (by positivity)) (by positivity)
      _ = rate*η^(3/2:ℝ)*(κ*Fintype.card I) := by ring
      _ ≤ _ := mul_le_mul (power_gain hp hη') hd (by positivity) (growth_pos hp hη').le

end FixedHost.Rank.PSD
