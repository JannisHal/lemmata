module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Far
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators
open Real (exp log)

/-! Preserve the first Fourier modes even when the shift is tiny. -/

variable {I X Y R : Type} [DecidableEq I] [Fintype I] [Fintype X] [Fintype Y]
  [Fintype R]

lemma diagonal_bound (A B : I → R → ℝ) {c : ℝ} (hc : c ≠ 0)
    (h : ∀ i j, (∑ r, A i r * B j r) = if i = j then c else 0) :
    Fintype.card I ≤ Fintype.card R := by
  have ha : LinearIndependent ℝ A := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro z hz j
    have hh : ∑ i, z i * (∑ r, A i r * B j r) = 0 := by
      simp only [mul_sum,← mul_assoc]
      rw [sum_comm]
      refine sum_eq_zero fun r _ => ?_
      rw [← sum_mul]
      have he := congrFun hz r
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] at he
      simp [he]
    simpa [h,mul_ite,hc] using hh
  simpa only [Module.finrank_pi] using ha.fintype_card_le_finrank

namespace Projection


variable (φ : X → Cube I) (ψ : Y → Cube I) (i j : I)

def entry (M : X → Y → ℝ) :=
  𝔼 x, 𝔼 y, M x y * chi {i} (φ x) * chi {j} (ψ y)

omit [DecidableEq I] [Fintype I] in
lemma product (f : X → ℝ) (g : Y → ℝ) :
    entry φ ψ i j (fun x y => f x * g y) = coeff φ f {i} * coeff ψ g {j} := by
  rw [coeff,coeff,dot,dot,Fintype.expect_mul_expect]
  exact expect_congr rfl fun _ _ => expect_congr rfl fun _ _ => by ring

omit [DecidableEq I] [Fintype I] in
lemma linear (a c : ℝ) (F G : X → Y → ℝ) :
    entry φ ψ i j (fun x y => a * F x y - c * G x y) =
      a * entry φ ψ i j F - c * entry φ ψ i j G := by
  simp only [entry,sub_mul,mul_assoc,expect_sub_distrib,← mul_expect _ _ a,← mul_expect _ _ c]

omit [DecidableEq I] [Fintype I] in
lemma factors {M : X → Y → ℝ} (F : NNFactors M R) :
    entry φ ψ i j M = ∑ r, coeff φ (F.left r) {i} * coeff ψ (F.right r) {j} := by
  simp_rw [← product]
  simp only [entry,F.value,sum_mul,expect_sum_comm]

variable {φ ψ} {t : ℕ}

omit [DecidableEq I] [Fintype I] in
lemma one (hφ : UniformTo φ t) (ht : 2 ≤ t) :
    coeff φ (fun _ => 1) {i} = 0 := by
  simp only [coeff,dot,one_mul]
  exact hφ _ (by simp) (by simp; omega)

variable [Nonempty X] [Nonempty Y]

omit [Fintype I] in
lemma letter (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (ht : 2 ≤ t)
    (η : ℝ) (k : I) :
    entry φ ψ i j (fun x y => bitCost (φ x k) (ψ y k) - η) =
      if k = i then if i = j then -1/2 else 0 else 0 := by
  have he : (fun x y => bitCost (φ x k) (ψ y k) - η) = fun x y =>
      (1/2-η)*((1:ℝ)*1) - (1/2)*(chi {k} (φ x) * chi {k} (ψ y)) := by
    funext x y
    simp
    ring
  rw [he,linear _ _ _ _ _ _ (fun _ _ => (1:ℝ)*1),
    product _ _ _ _ (fun _ => 1) (fun _ => 1),one _ hφ ht,product]
  unfold coeff
  rw [hφ.orth _ _ (by simpa),hψ.orth _ _ (by simpa)]
  by_cases hk : k = i
  · subst k
    by_cases hij : i = j <;> simp [hij]
    ring
  · simp [hk]

lemma distance [Nonempty I] (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (ht : 2 ≤ t)
    (η : ℝ) :
    entry φ ψ i j (fun x y => gap η (φ x) (ψ y)) =
      if i = j then (-1/2:ℝ) / Fintype.card I else 0 := by
  let M := fun (k : I) (x : X) (y : Y) => bitCost (φ x k) (ψ y k) - η
  have he : (fun x y => gap η (φ x) (ψ y)) = fun x y => 𝔼 k, M k x y := by
    funext x y
    simp [M,gap,expect_sub_distrib]
  have hu : entry φ ψ i j (fun x y => 𝔼 k, M k x y) = 𝔼 k, entry φ ψ i j (M k) := by
    simp only [entry,expect_mul]
    rw [expect_comm (ι := I) (κ := X)]
    exact expect_congr rfl fun _ _ => expect_comm _ _ _
  rw [he,hu,Fintype.expect_eq_sum_div_card]
  simp only [M,letter _ _ hφ hψ ht]
  by_cases hij : i = j <;> simp [hij]

end Projection

variable [Nonempty X] [Nonempty Y] [Nonempty I]
  {E : Type} [AddCommGroup E] [Module ℝ E]

/-- Every equation costs at least one LP inequality. The extra
homogenizing coordinate has zero projection on every first mode. -/
theorem ordinary_lp {φ : X → Cube I} {ψ : Y → Cube I} {t : ℕ} {η : ℝ}
    (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (ht : 2 ≤ t)
    (P : AffineLP (fun x y => gap η (φ x) (ψ y)) E R) :
    Fintype.card I ≤ Fintype.card R := by
  refine diagonal_bound (fun i r => coeff φ (P.factor.left (some r)) {i})
    (fun j r => coeff ψ (P.factor.right (some r)) {j})
    (c := (-1/2:ℝ) / Fintype.card I) (by have := Fintype.card_pos (α := I); positivity) ?_
  intro i j
  have he := Projection.factors φ ψ i j P.factor
  have h0 : P.factor.right none = fun _ => 1 := rfl
  rw [Projection.distance i j hφ hψ ht η,Fintype.sum_option,h0,
    Projection.one j hψ ht,mul_zero,zero_add] at he
  exact he.symm

lemma coset_ordinary {V : Type} [DecidableEq V] [Fintype V] {S : I → Finset V}
    {b : Cube I} {t : ℕ} {η : ℝ} (hi : IndependentTo S t) (ht : 2 ≤ t)
    (P : AffineLP (crossSlack S b η) E R) :
    Fintype.card I ≤ Fintype.card R := by
  apply ordinary_lp (E := E) (η := η) (translate_uniform hi b) (evaluate_uniform hi) ht
  simp only [cross_gap]
  exact P

end FixedHost.Rank
