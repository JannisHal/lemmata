module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Nonnegative
public import Lemmata.BoundedIndependence.FixedHost.Transfer
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

/-!
A parity system with no short binary dependency supplies both uniform
encodings. Assignment variables are unrestricted. Targets may repeat
syndromes, and the same equations are used on both sides.
-/
variable {I V R : Type} [DecidableEq V] [Fintype V] [DecidableEq I] [Fintype I]

def IndependentTo (S : I → Finset V) (t : ℕ) : Prop :=
  ∀ s : Finset I, s ≠ ∅ → s.card ≤ t → ∃ v, Odd (s.filter (fun i => v ∈ S i)).card

def evaluate (S : I → Finset V) (x : Cube V) : Cube I := fun i => parity (S i) x
def translate (S : I → Finset V) (b : Cube I) (x : Cube V) : Cube I :=
  fun i => b i ^^ evaluate S x i

omit [Fintype V] in
lemma sign_parity (A : Finset V) (x : Cube V) : sign (parity A x) = chi A x := by
  induction A using Finset.induction_on with
  | empty => simp [parity,sign]
  | @insert i A hi ih =>
    have he : parity (insert i A) x = (x i ^^ parity A x) := by
      unfold parity
      rw [sum_insert hi,Nat.add_mod]
      generalize h : (∑ j ∈ A, (x j).toNat) % 2 = a
      rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;> cases x i <;> decide
    rw [he,sign_add,ih,chi,chi,prod_insert hi]

omit [DecidableEq I] [Fintype I] in
lemma evaluate_uniform {S : I → Finset V} {t : ℕ} (ht : IndependentTo S t) :
    UniformTo (evaluate S) t := by
  intro s hn hd
  obtain ⟨v,hv⟩ := ht s hn hd
  let flip := fun x : Cube V => fun i => if i = v then !(x i) else x i
  have hf : Function.Involutive flip := by
    intro x
    funext j
    by_cases h : j = v <;> simp [flip,h]
  apply char_zero _ _ hf.toPerm
  intro x
  have he : ∀ i, sign (evaluate S (flip x) i) =
      (if v ∈ S i then (-1:ℝ) else 1)*sign (evaluate S x i) := by
    intro i
    simp only [evaluate,sign_parity,chi]
    have he : (∏ j ∈ S i, sign (flip x j)) =
        ∏ j ∈ S i, (if v = j then (-1:ℝ) else 1)*sign (x j) := by
      refine prod_congr rfl ?_
      intro j _
      by_cases hj : v = j
      · subst j
        cases hh : x v <;> simp [flip,hh,sign]
      · simp [flip,hj,Ne.symm hj]
    rw [he,prod_mul_distrib,prod_ite_eq _ v (fun _ => (-1:ℝ))]
  change (∏ i ∈ s, sign (evaluate S (flip x) i)) = -∏ i ∈ s, sign (evaluate S x i)
  simp only [he,prod_mul_distrib,prod_ite (p := fun i => v ∈ S i),prod_const,one_pow,
    mul_one,hv.neg_one_pow,neg_one_mul]

omit [DecidableEq I] [Fintype I] in
lemma translate_uniform {S : I → Finset V} {t : ℕ} (ht : IndependentTo S t) (b : Cube I) :
    UniformTo (translate S b) t := by
  intro s hn hd
  have he : ∀ x, chi s (translate S b x) = chi s b * chi s (evaluate S x) :=
    fun x => chi_add s b (evaluate S x)
  simp only [he,← mul_expect, evaluate_uniform ht s hn hd,mul_zero]

omit [Fintype V] [DecidableEq I] [DecidableEq V] in
lemma cross_gap (S : I → Finset V) (b : Cube I) (x y : Cube V) (η : ℝ) :
    gap η (translate S b x) (evaluate S y) =
      (crossWeight S b x y : ℝ)/Fintype.card I - η := by
  have he : ∀ i, bitCost (translate S b x i) (evaluate S y i) =
      ((b i ^^ parity (S i) (fun v => x v ^^ y v)).toNat : ℝ) := by
    intro i
    rw [sum_xor,translate,evaluate,evaluate]
    cases b i <;> cases parity (S i) x <;> cases parity (S i) y <;> simp [bitCost]
  simp only [gap,he,Fintype.expect_eq_sum_div_card,crossWeight,Nat.cast_sum]

theorem single_coset [Fintype R] [Nonempty I] {S : I → Finset V} {d t : ℕ} {η ε : ℝ}
    (ht : IndependentTo S t) (b : Cube I) (hd : 2*d ≤ t) (hd' : 1 ≤ d)
    (hη : 0 ≤ η) (hη' : η ≤ 1) (he : 0 ≤ ε)
    (h : PositiveApprox I d (1-η/2) ε)
    (F : NNFactors (fun x y => (crossWeight S b x y : ℝ)/Fintype.card I - η) R) :
    η + η^2/4 ≤ 4*ε * Fintype.card R := by
  apply nonnegative_rank (R := R) (translate_uniform ht b) (evaluate_uniform ht)
    hd hd' hη hη' he h
  simp only [cross_gap]
  exact F

end FixedHost.Rank
