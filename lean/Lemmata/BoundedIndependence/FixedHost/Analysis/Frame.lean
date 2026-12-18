module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Energy
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

variable {I : Type} [DecidableEq I] [Fintype I]

/-!
Finite families of scalar functions, viewed as the columns of one square
factor. The column type changes when squares are added or noise is applied.
-/
structure Frame (I : Type) where
  J : Type
  inst : Fintype J
  val : J → Field I

attribute [instance] Frame.inst

namespace Frame

def single (f : Field I) : Frame I where
  J := Unit
  inst := inferInstance
  val := fun _ => f

def join (F G : Frame I) : Frame I where
  J := F.J ⊕ G.J
  inst := inferInstance
  val := Sum.elim F.val G.val

def map (F : Frame I) (f : Field I → Field I) : Frame I where
  J := F.J
  inst := F.inst
  val := fun j => f (F.val j)

abbrev diff (F : Frame I) (g : F.J → Field I) : Frame I where
  J := F.J
  inst := F.inst
  val := fun j x => g j x - F.val j x

def expand (F : Frame I) (a : ℝ) (c : Finset I → ℝ) : Frame I where
  J := F.J × Finset I
  inst := inferInstance
  val := fun j x => c j.2 * partialNoise a j.2 (F.val j.1) x

def mass (F : Frame I) (x : Cube I) : ℝ := ∑ j, F.val j x ^ 2
def bump (F : Frame I) (a u : ℝ) (x : Cube I) : ℝ := ∑ j, energy a u (F.val j) x

variable (F G : Frame I) (f : Field I) (a u : ℝ) (x : Cube I)
omit [DecidableEq I] [Fintype I] in
lemma mass_nn : 0 ≤ F.mass x := sum_nonneg fun _ _ => sq_nonneg _

omit [DecidableEq I] [Fintype I] in
@[simp] lemma mass_single : (single f).mass x = f x ^ 2 := by
  change (∑ _ : Unit, f x ^ 2) = _
  simp

omit [DecidableEq I] [Fintype I] in
@[simp] lemma mass_join : (F.join G).mass x = F.mass x + G.mass x := by
  change (∑ j : F.J ⊕ G.J, Sum.elim F.val G.val j x ^ 2) = _
  rw [Fintype.sum_sum_type]
  rfl

@[simp] lemma bump_single : (single f).bump a u x = energy a u f x := by
  change (∑ _ : Unit, energy a u f x) = _
  simp

@[simp] lemma bump_join : (F.join G).bump a u x = F.bump a u x + G.bump a u x := by
  change (∑ j : F.J ⊕ G.J, energy a u (Sum.elim F.val G.val j) x) = _
  rw [Fintype.sum_sum_type]
  rfl

lemma bump_nn (hu : 0 ≤ u) : 0 ≤ F.bump a u x :=
  sum_nonneg fun _ _ => energy_nn a hu _ _

lemma bump_noise : F.bump a (1-a^2) = noise a F.mass := by
  funext y
  unfold bump mass
  simp only [energy_noise,noise_sum]

lemma bump_mono {u v : ℝ} (hu : 0 ≤ u) (hv : u ≤ v) :
    F.bump a u x ≤ F.bump a v x :=
  sum_le_sum fun _ _ => energy_mono a hu hv _ _

lemma mass_expand (c : Finset I → ℝ) : (F.expand a c).mass x =
    ∑ j : F.J, ∑ U, (c U)^2 * partialNoise a U (F.val j) x ^ 2 := by
  change (∑ j : F.J × Finset I, (c j.2 * partialNoise a j.2 (F.val j.1) x)^2) = _
  simp only [Fintype.sum_prod_type,mul_pow]

lemma bump_expand (c : Finset I → ℝ) (b v : ℝ) : (F.expand a c).bump b v x =
    ∑ j : F.J, ∑ U, (c U)^2 * energy b v (partialNoise a U (F.val j)) x := by
  change (∑ j : F.J × Finset I,
    energy b v (fun y => c j.2 * partialNoise a j.2 (F.val j.1) y) x) = _
  simp only [Fintype.sum_prod_type,energy_mul]

lemma bump_expand_le {c : Finset I → ℝ} {C w : ℝ}
    (hc : ∀ U, c U ^ 2 ≤ C * w^U.card) (b : ℝ) {v : ℝ} (hv : 0 ≤ v) :
    (F.expand a c).bump b v x ≤ C * F.bump (a*b) (w+a^2*v) x := by
  rw [bump_expand]
  simp only [bump,mul_sum,← energy_nested a w b v]
  refine sum_le_sum fun _ _ => sum_le_sum fun U _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hc U) (energy_nn b hv _ _)

def dampen (F : Frame I) (a : ℝ) : Frame I :=
  F.expand a fun U => √((1-a^2)^U.card)

def cut (F : Frame I) (a L : ℝ) : Frame I :=
  F.expand a fun U => if (U.card : ℝ) ≤ L then √((1-a^2)^U.card) else 0

def tail (F : Frame I) (a L : ℝ) (x : Cube I) : ℝ :=
  noise a F.mass x - (F.cut a L).mass x

lemma mass_dampen (ha : a^2 ≤ 1) : (F.dampen a).mass = noise a F.mass := by
  funext y
  rw [← bump_noise,dampen,mass_expand]
  simp only [bump,energy_sum,Real.sq_sqrt (pow_nonneg (sub_nonneg.mpr ha) _)]

lemma bump_dampen (ha : a^2 ≤ 1) (b v : ℝ) :
    (F.dampen a).bump b v x = F.bump (a*b) (1-a^2+a^2*v) x := by
  rw [dampen,bump_expand]
  simp only [bump,Real.sq_sqrt (pow_nonneg (sub_nonneg.mpr ha) _),energy_nested]

lemma tail_sum (ha : a^2 ≤ 1) (L : ℝ) :
    F.tail a L x = ∑ j : F.J, ∑ U : Finset I,
      if (U.card : ℝ) ≤ L then 0 else (1-a^2)^U.card * partialNoise a U (F.val j) x ^ 2 := by
  rw [tail,← bump_noise,cut,mass_expand]
  unfold bump
  simp only [energy_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => sum_congr rfl fun U _ => ?_
  split
  · rw [Real.sq_sqrt (pow_nonneg (sub_nonneg.mpr ha) _),sub_self]
  · ring

lemma tail_nn (ha : a^2 ≤ 1) (L : ℝ) : 0 ≤ F.tail a L x := by
  rw [tail_sum F _ _ ha]
  refine sum_nonneg fun _ _ => sum_nonneg fun _ _ => ?_
  split
  · exact le_rfl
  · exact mul_nonneg (pow_nonneg (sub_nonneg.mpr ha) _) (sq_nonneg _)

lemma mass_cut (ha : a^2 ≤ 1) (L : ℝ) : (F.cut a L).mass x ≤ noise a F.mass x :=
  sub_nonneg.mp (F.tail_nn a x ha L)

lemma tail_le (L : ℝ) : F.tail a L x ≤ noise a F.mass x :=
  sub_le_self _ (mass_nn _ _)

lemma tail_markov (ha : a^2 ≤ 1) (L r v : ℝ) (hv : 0 ≤ v)
    (h : ∀ k : ℕ, L < k → Real.exp r * (1-a^2)^k ≤ v^k) :
    Real.exp r * F.tail a L x ≤ F.bump a v x := by
  rw [tail_sum F _ _ ha]
  simp only [bump,energy_sum,mul_sum]
  refine sum_le_sum fun _ _ => sum_le_sum fun U _ => ?_
  split
  · rw [mul_zero]
    exact mul_nonneg (pow_nonneg hv _) (sq_nonneg _)
  · rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h _ (lt_of_not_ge (by assumption))) (sq_nonneg _)

lemma tail_diff (ha : a^2 ≤ 1) (L : ℝ) (g : F.J → Field I) :
    (mk F.J F.inst g).tail a L x ≤
      2 * F.tail a L x + 2 * noise a (F.diff g).mass x := by
  have hh : (mk F.J F.inst g).tail a L x ≤
      2 * F.tail a L x + 2 * (F.diff g).tail a L x := by
    rw [tail_sum _ _ _ ha,tail_sum _ _ _ ha,tail_sum _ _ _ ha]
    simp only [diff,partial_sub,mul_sum]
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun U _ => ?_
    split
    · simp
    · have hp := pow_nonneg (sub_nonneg.mpr ha) U.card
      nlinarith [mul_nonneg hp (sq_nonneg
        (partialNoise a U (g j) x - 2*partialNoise a U (F.val j) x))]
  exact hh.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((F.diff g).tail_le a x L) (by norm_num)))

end Frame
end FixedHost.Rank
