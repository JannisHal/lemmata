module

public import Lemmata.TspBounds.Weighted.MatrixChain

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Exact summation of a block, including its two internal links.
These identities turn the norm bound into a generating-function bound. -/
noncomputable section
namespace TspWeighted
open Finset TspCount FixedHost.Rank

def leafReading (g : Bool) (x : Cube (Fin 3)) : Reading := (g,x 0,x 1,x 2)
def sideBits (x : Cube Phase) (a : Bool) (c : Fin 3) := x (a,c)

def raw (i j : Bool) (x : Cube Phase) (g : Cube Bool) :=
  mass true (i,g false,j,g true) * ∏ a, mass false (leafReading (g a) (sideBits x a))

def weight (i j : Bool) (x : Cube Phase) := ∑ g, raw i j x g

lemma weight_nn (i j : Bool) (x : Cube Phase) : 0 ≤ weight i j x :=
  sum_nonneg fun _ _ => mul_nonneg (mass_nn _ _) (prod_nonneg fun _ _ => mass_nn _ _)

/-- The upper paired bit is the outer summation in the matrix-vector product. -/
def triple : Bool × Bool × Bool ≃ Cube (Fin 3) where
  toFun p i := match i.val with | 0 => p.2.1 | 1 => p.1 | _ => p.2.2
  invFun x := (x 1,x 0,x 2)
  left_inv _ := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

lemma sum_leaf (X : Phase → Vec) (a g : Bool) :
    (∑ x : Cube (Fin 3), mass false (leafReading g x) * ∏ r, X (a,r) (x r)) =
      message X a g := by
  rw [← Equiv.sum_comp triple,Fintype.sum_prod_type,message,applyM]
  apply sum_congr rfl
  intro b _
  rw [Fintype.sum_prod_type,matrix,sum_mul]
  apply sum_congr rfl
  intro c _
  rw [sum_mul]
  apply sum_congr rfl
  intro d _
  rw [Fin.prod_univ_three]
  change mass false (g,c,b,d) * (X (a,0) c * X (a,1) b * X (a,2) d) =
    mass false (g,c,b,d) * X (a,0) c * X (a,2) d * X (a,1) b
  ring

lemma split_sum {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (F : I → Cube J → ℝ) :
    (∑ x : Cube (I × J), ∏ i, F i (fun j => x (i,j))) = ∏ i, ∑ x, F i x := by
  rw [Fintype.prod_sum]
  exact (Equiv.curry I J Bool).sum_comp (fun y => ∏ i, F i (y i))

lemma sum_raw (i j : Bool) (g : Cube Bool) (X : Phase → Vec) :
    (∑ x, raw i j x g * ∏ q, X q (x q)) =
      mass true (i,g false,j,g true) * ∏ a, message X a (g a) := by
  let f (a : Bool) (y : Cube (Fin 3)) := mass false (leafReading (g a) y) * ∏ r, X (a,r) (y r)
  calc
    _ = mass true (i,g false,j,g true) * ∑ x : Cube Phase,
          ∏ a, f a (fun r => x (a,r)) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [Fintype.prod_prod_type (fun q => X q (x q))]
      simp only [f,prod_mul_distrib,raw,mul_assoc]; rfl
    _ = _ := by rw [split_sum f]; simp only [f,sum_leaf]

def pair : Bool × Bool ≃ Cube Bool where
  toFun p b := if b then p.2 else p.1
  invFun f := (f false,f true)
  left_inv _ := rfl
  right_inv f := by funext b; cases b <;> rfl

lemma sum_block (X : Phase → Vec) (i j : Bool) :
    (∑ x : Cube Phase, weight i j x * ∏ q, X q (x q)) = kernel X i j := by
  simp only [weight,sum_mul]
  rw [sum_comm]
  simp_rw [sum_raw]
  rw [← Equiv.sum_comp pair,Fintype.sum_prod_type,kernel,matrix]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_bool]
  change mass true (i,a,j,b) * (message X true b * message X false a) =
    mass true (i,a,j,b) * message X false a * message X true b
  ring

end TspWeighted
