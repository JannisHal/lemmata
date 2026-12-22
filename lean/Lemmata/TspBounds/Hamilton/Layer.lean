module

public import Lemmata.TspBounds.Hamilton.Average
public import Lemmata.TspBounds.Common.Shuffle
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Sum over the input and output words of one layer and expose one
uniform shuffle. The same shuffle is used at both ends of each row. -/

noncomputable section
namespace Hamilton
open Finset TspCount Row
open FixedHost.Rank (Cube)
open scoped BigOperators

abbrev Lane (n : ℕ) := Fin n × Fin 3
abbrev Word (n : ℕ) := Cube (Lane n)
abbrev Shuffle (n : ℕ) := Equiv.Perm (Lane n)
variable {n : ℕ}

def triples (n : ℕ) : Word n ≃ (Fin n → Bits) where
  toFun x i := (x (i,0),x (i,1),x (i,2))
  invFun v z := ![(v z.1).1,(v z.1).2.1,(v z.1).2.2] z.2
  left_inv x := by
    funext ⟨i,c⟩
    fin_cases c <;> rfl
  right_inv _ := rfl

def batch (x y : Word n) : ℝ := ∏ i, mix (triples n x i) (triples n y i)

lemma batch_nn (x y : Word n) : 0 ≤ batch x y :=
  prod_nonneg fun _ _ => mix_nonneg _ _

lemma regroup (f : Bool → ℝ) (x : Word n) :
    coeff f x = ∏ i, val f (triples n x i) := by
  rw [coeff,Fintype.prod_prod_type]
  simp only [Fin.prod_univ_three]
  rfl

lemma product_sum {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (f : J → J → ℝ) :
    (∑ x : I → J, ∑ y : I → J, ∏ i, f (x i) (y i)) =
    (∑ a, ∑ b, f a b) ^ Fintype.card I := by
  have he (x : I → J) :
      (∑ y : I → J, ∏ i, f (x i) (y i)) = ∏ i, ∑ b, f (x i) b :=
    (Fintype.prod_sum (fun i j => f (x i) j)).symm
  simp_rw [he]
  rw [← Fintype.prod_sum (fun _ : I => fun j => ∑ b, f j b)]
  simp

lemma batch_bound (n : ℕ) (f g : Bool → ℝ) (hf : UnitPair f) (hg : UnitPair g) :
    (∑ x : Word n, ∑ y, batch x y * (coeff f x * coeff g y)) ≤ lam^n := by
  have hc := contraction f g ⟨fun b => (hf.pos b).le,hf.normal⟩
    ⟨fun b => (hg.pos b).le,hg.normal⟩
  let h (a b : Bits) := mix a b * (val f a * val g b)
  have hn (a b : Bits) : 0 ≤ h a b := by
    have hv (u : Bool → ℝ) (hu : UnitPair u) (v : Bits) : 0 ≤ val u v :=
      mul_nonneg (mul_nonneg (hu.pos _).le (hu.pos _).le) (hu.pos _).le
    exact mul_nonneg (mix_nonneg _ _) (mul_nonneg (hv f hf _) (hv g hg _))
  calc
    _ = ∑ x : Fin n → Bits, ∑ y : Fin n → Bits, ∏ i, h (x i) (y i) := by
      refine Fintype.sum_equiv (triples n) _ _ fun x => Fintype.sum_equiv (triples n) _ _ fun y => ?_
      rw [regroup,regroup]
      simp only [h,prod_mul_distrib,batch]
    _ = (∑ a, ∑ b, h a b)^n := by rw [product_sum,Fintype.card_fin]
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun a _ => sum_nonneg fun b _ => hn a b) hc n

def loss (n : ℕ) : ℝ := (Fintype.card (Lane n)+1:ℝ)^3 * lam^n

lemma loss_pos (n : ℕ) : 0 < loss n := by
  have := lam_pos
  unfold loss
  positivity

lemma batch_amp (n : ℕ) (f : Bool → ℝ) (hf : UnitPair f) :
    (∑ x : Word n, (∑ y, batch x y * amp y) * coeff f x) ≤
      (Fintype.card (Lane n)+1:ℝ)^2 * lam^n := by
  let H (y : Word n) := ∑ x, batch x y * coeff f x
  have hh (y : Word n) : 0 ≤ H y :=
    sum_nonneg fun x _ => mul_nonneg (batch_nn _ _) (coeff_pos hf _).le
  have comm (v : Word n → ℝ) :
      (∑ x, (∑ y, batch x y * v y) * coeff f x) = ∑ y, H y * v y := by
    simp only [H,sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_right_comm _ _ _
  rw [comm]
  apply amp_by_sum H hh
  intro g hg
  rw [← comm]
  simpa only [sum_mul,mul_right_comm _ (coeff g _) (coeff f _),mul_assoc]
    using batch_bound n f g hf hg

theorem layer (x : Word n) :
    (𝔼 σ : Shuffle n, ∑ y : Word n, batch (x ∘ σ) (y ∘ σ) * amp y) ≤ loss n * amp x := by
  let f (z : Word n) := ∑ y, batch z y * amp y
  have hf (z : Word n) : 0 ≤ f z :=
    sum_nonneg fun y _ => mul_nonneg (batch_nn _ _) (amp_pos _).le
  calc
    _ = 𝔼 σ : Shuffle n, f (x ∘ σ) := by
      apply expect_congr rfl
      intro σ _
      refine Fintype.sum_equiv (move σ) _ _ ?_
      intro y
      exact congrArg (batch (x ∘ σ) (y ∘ σ) * ·)
        (amp_same y (y ∘ σ) (amp_invariant y σ)).symm
    _ ≤ _ := (shuffle f hf x).trans <| by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (batch_amp n _ (unit (ones_le x))) (by positivity)) (amp_pos x).le).trans ?_
      unfold loss
      exact le_of_eq (by ring)

end Hamilton
