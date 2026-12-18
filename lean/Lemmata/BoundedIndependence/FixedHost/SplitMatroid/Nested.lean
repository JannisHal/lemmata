module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Projection
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
These finite hypotheses capture the uses of evaluation codes.
The product requirement concerns vectors of values. No algebraic
function field is needed once the spaces have been supplied.
-/
variable {m h a r k : ℕ} {F : Type} [_root_.Field F]

def Zeros (C : Submodule F (Vec F m)) (a : ℕ) : Prop :=
  ∀ f ∈ C, ∀ T : Finset (Fin m), a < T.card → (∀ i ∈ T, f i = 0) → f = 0

structure Nested (F : Type) [_root_.Field F] (m r a k : ℕ) where
  code : Submodule F (Vec F m)
  plus : Submodule F (Vec F m)
  shift : Vec F m
  aux : Submodule F (Vec F m)
  prod : Submodule F (Vec F m)
  sub : code ≤ plus
  member : shift ∈ plus
  outside : shift ∉ code
  project : Projects code k
  distance : Zeros plus a
  inside : aux ≤ prod
  multiply : ∀ f ∈ code, ∀ d ∈ aux, f*d ∈ prod
  dim : Nat.card F^(m-r) ≤ Nat.card aux
  zero : Zeros prod r
  short : a+r < m
  separate : a+m ≤ r+r

namespace Nested
variable (A : Nested F m r a k)

include A in
lemma recover (f : Vec F m) (hf : f ∈ A.code) (d : Vec F m) (hd : d ∈ A.aux)
    (hn : d ≠ 0) (hh : f*d = 0) : f = 0 := by
  classical
  by_contra he
  let T := univ.filter (fun i => f i = 0)
  have hc : T.card ≤ a := le_of_not_gt (fun h => he
    (A.distance _ (A.sub hf) T h fun _ hi => (mem_filter.mp hi).2))
  have hs := card_filter_add_card_filter_not (s := univ) (fun i => f i = 0)
  rw [card_univ,Fintype.card_fin] at hs
  have ht := A.short
  unfold T at hc
  apply hn
  apply A.zero _ (A.inside hd) (univ.filter (fun i => ¬f i = 0)) (by omega)
  intro i hi
  exact (mul_eq_zero.mp (show f i * d i = 0 from congrFun hh i)).resolve_left
    (mem_filter.mp hi).2

def spaces [Fintype F] : Spaces F m r where
  code := A.code
  aux := A.aux
  prod := A.prod
  inside := A.inside
  multiply := A.multiply
  enough s hs := by
    refine lt_of_lt_of_le ?_ A.dim
    have hh : 1 < Nat.card F := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    exact pow_lt_pow_right₀ hh (by omega)
  zero := A.zero
  recover := A.recover

theorem agreement (σ : Cube (Fin h) ≃ F) {x y : Vec F m}
    (hx : x ∈ A.plus) (hy : y ∈ A.plus) (hn : x ≠ y) :
    (same (asWord σ x) (asWord σ y)).card ≤ a := by
  apply le_of_not_gt
  intro hc
  apply hn
  apply sub_eq_zero.mp
  apply A.distance _ (A.plus.sub_mem hx hy) _ hc
  intro i hi
  exact sub_eq_zero.mpr (σ.symm.injective (show σ.symm (x i) = σ.symm (y i) from
    (mem_filter.mp hi).2))

lemma different (x y : A.code) : x.val ≠ y.val + A.shift := by
  intro he
  apply A.outside
  have hv := A.code.sub_mem x.property y.property
  rwa [he,add_sub_cancel_left] at hv

end Nested

end FixedHost.Rank.SplitMatroid
