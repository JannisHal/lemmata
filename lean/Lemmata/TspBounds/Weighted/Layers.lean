module

public import Lemmata.TspBounds.Weighted.Color

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Average over independent permutations in all layers of one colour.
A single-pattern estimate tensorizes before summing over the list order. -/
noncomputable section
namespace TspWeighted
open Finset TspCount
open scoped BigOperators
open FixedHost.Rank (Cube)
variable {l n : ℕ}

def slice (x : Word l n) (j : Level l) : Cube (Fin n) := fun i => x (j,i)
def scatter (σ : Shuffles l n) (x : Word l n) : Word l n :=
  fun p => x (p.1,σ p.1 p.2)
def amps (x : Word l n) := ∏ j, amp (slice x j)
def kernelVec (x : Word l n) (j : Level l) := vec n (ones (slice x j))

lemma unit_vec (x : Word l n) (j) : UnitPair (kernelVec x j) :=
  unit (by simpa using ones_le (slice x j))

lemma amps_nn (x : Word l n) : 0 ≤ amps x := prod_nonneg fun _ _ => (amp_pos _).le

lemma amps_sq : (∑ x : Word l n, amps x ^ 2) = (n+1:ℝ)^(6*l) := by
  have he := split_sum (I := Level l) (J := Fin n) (fun _ x => amp x ^ 2)
  simp only [energy,Fintype.card_fin,prod_const,card_univ,level_card] at he
  simp only [amps,← prod_pow]
  exact he

def hit (x y : Cube (Fin n)) (π : Equiv.Perm (Fin n)) : ℝ := if x ∘ π = y then 1 else 0

lemma pointwise (x y : Cube (Fin n)) :
    (𝔼 π, hit x y π) ≤ amp x * ((n+1:ℝ) * coeff (vec n (ones x)) y) := by
  have hh := shuffle (fun z => if z = y then 1 else 0) (by intro z; split <;> simp) x
  simpa [hit,ite_mul] using hh

lemma hits (σ : Shuffles l n) (x y : Word l n) :
    (∏ j, hit (slice x j) (slice y j) (σ j)) = if scatter σ x = y then 1 else 0 := by
  by_cases h : scatter σ x = y
  · subst y
    have hh (j) : slice x j ∘ σ j = slice (scatter σ x) j := rfl
    simp [hit,hh]
  rw [ite_eq_right h]
  have he : ∃ j, slice x j ∘ σ j ≠ slice y j := by
    by_contra! hh
    exact h (by funext p; exact congrFun (hh p.1) p.2)
  obtain ⟨j,hj⟩ := he
  exact prod_eq_zero (mem_univ j) (ite_eq_right hj)

lemma scatter_bound (x y : Word l n) :
    (𝔼 σ : Shuffles l n, if scatter σ x = y then (1:ℝ) else 0) ≤
      amps x * ((n+1:ℝ)^(6*l) * test (kernelVec x) y) := by
  simp_rw [← hits]
  rw [mean_prod (fun j => hit (slice x j) (slice y j))]
  refine (prod_le_prod₀ (fun _ _ => expect_nonneg fun _ _ => by unfold hit; split <;> simp)
    (fun j _ => pointwise (slice x j) (slice y j))).trans_eq ?_
  rw [prod_mul_distrib,prod_mul_distrib,prod_const,card_univ,level_card,test,
    Fintype.prod_prod_type (fun r => kernelVec x r.1 (y r))]
  rfl

def factor (l n : ℕ) := (n+1:ℝ)^(6*l) * (2*P^l)^n

lemma factor_nn : 0 ≤ factor l n := by have := P_pos; unfold factor; positivity

theorem layer_bound (x : Word l n) (c : Color) :
    (𝔼 σ : Shuffles l n, colorMass c (scatter σ x)) ≤ amps x * factor l n := by
  have he (σ) : colorMass c (scatter σ x) =
      ∑ y, colorMass c y * (if scatter σ x = y then (1:ℝ) else 0) := by simp
  simp_rw [he,expect_sum_comm,← mul_expect]
  calc
    _ ≤ ∑ y, colorMass c y * (amps x * ((n+1:ℝ)^(6*l) * test (kernelVec x) y)) :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (scatter_bound x y) (color_nn _ _)
    _ = amps x * ((n+1:ℝ)^(6*l) * ∑ y, colorMass c y * test (kernelVec x) y) := by
      simp only [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (color_bound c _ (unit_vec x)) (by positivity)) (amps_nn x)

end TspWeighted
