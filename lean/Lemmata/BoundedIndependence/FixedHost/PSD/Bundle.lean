module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Correction
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

/-! Each member of a bundle depends linearly on the direction.
A single choice of coefficients thus works for all quadratic forms. -/

variable {I R : Type} [DecidableEq I] [Fintype I] [Fintype R]

abbrev Forms (I R : Type) := Vec R → Field I

def Positive (W : Forms I R) : Prop :=
  ∀ x, ∃ S : Mat R, S.PosSemidef ∧ ∀ v, quad S v = W v x

def Dominates (W : Forms I R) (g : Field I) : Prop :=
  ∀ v x, W v x ≤ norm2 v * g x

def diffuse (a : ℝ) (W : Forms I R) : Forms I R := fun v => heat a (W v)

structure Bundle (I R : Type) where
  J : Type
  inst : Fintype J
  atX : Cube I → Vec R →ₗ[ℝ] Vec J

attribute [instance] Bundle.inst

namespace Bundle

variable (A B : Bundle I R) (v : Vec R) (x : Cube I)

def slice : Frame I where
  J := A.J
  inst := A.inst
  val j x := A.atX x v j

def form : Forms I R := fun v => (A.slice v).mass

omit [DecidableEq I] [Fintype I] [Fintype R] in
lemma form_eq : A.form v x = norm2 (A.atX x v) := by
  rw [norm2_sum]
  rfl

omit [DecidableEq I] [Fintype I] in
lemma positive : Positive A.form := by
  intro x
  obtain ⟨S,hS,h⟩ := representation (A.atX x)
  exact ⟨S,hS,fun v => (h v).trans (A.form_eq v x).symm⟩

def nil (I R : Type) : Bundle I R where
  J := Unit
  inst := inferInstance
  atX _ := 0

def join : Bundle I R where
  J := A.J ⊕ B.J
  inst := inferInstance
  atX x := {
    toFun v := Sum.elim (A.atX x v) (B.atX x v)
    map_add' v w := by funext j; cases j <;> simp
    map_smul' t v := by funext j; cases j <;> simp
  }

omit [DecidableEq I] [Fintype I] [Fintype R] in
lemma slice_join : (A.join B).slice v = (A.slice v).join (B.slice v) := by
  change Frame.mk _ _ _ = Frame.mk _ _ _
  congr 1
  funext j y
  cases j <;> rfl

omit [DecidableEq I] [Fintype I] [Fintype R] in
@[simp] lemma form_join : (A.join B).form v x = A.form v x + B.form v x := by
  rw [form_eq,form_eq,form_eq]
  exact norm2_pair (A.atX x v) (B.atX x v)

omit [DecidableEq I] [Fintype I] [Fintype R] in
lemma slice_nil : (nil I R).slice v = Frame.single (fun _ => 0) := rfl

omit [Fintype R] in
lemma partial_add (s : ℝ) (U : Finset I) (f g : Field I) :
    partialNoise s U (fun x => f x + g x) =
      fun x => partialNoise s U f x + partialNoise s U g x := by
  funext x
  simp only [partialNoise,coeff_add,add_mul,sum_add_distrib]

def expand (a : ℝ) (c : Finset I → ℝ) : Bundle I R where
  J := A.J × Finset I
  inst := inferInstance
  atX x := {
    toFun v j := c j.2 * partialNoise a j.2 (fun y => A.atX y v j.1) x
    map_add' v w := by
      funext j
      simp only [map_add,Pi.add_apply,partial_add,mul_add]
    map_smul' t v := by
      funext j
      simp only [map_smul,Pi.smul_apply,smul_eq_mul,partial_mul,RingHom.id_apply]
      ring
  }

def dampen (a : ℝ) := A.expand a fun U => √((1-a^2)^U.card)
def cut (a L : ℝ) := A.expand a fun U =>
  if (U.card : ℝ) ≤ L then √((1-a^2)^U.card) else 0
def preCut (t L : ℝ) := A.expand (rho t) fun U =>
  if (U.card : ℝ) ≤ L then √((1-rho (t+t)^2)^U.card) else 0

def tail (a L : ℝ) : Forms I R := fun v => (A.slice v).tail a L

omit [Fintype R] in
lemma slice_cut (a L : ℝ) : (A.cut a L).slice v = (A.slice v).cut a L := rfl
omit [Fintype R] in
lemma slice_dampen (a : ℝ) : (A.dampen a).slice v = (A.slice v).dampen a := rfl
omit [Fintype R] in
lemma slice_preCut (t L : ℝ) : (A.preCut t L).slice v = (A.slice v).preCut t L := rfl

omit [Fintype R] in
lemma tail_eq (a L : ℝ) :
    A.tail a L v = fun y => noise a (A.form v) y - (A.cut a L).form v y := rfl

end Bundle

variable {W : Forms I R} {g : Field I} {a : ℝ}

omit [DecidableEq I] [Fintype I] in
lemma Positive.nn (h : Positive W) (v : Vec R) (x : Cube I) : 0 ≤ W v x := by
  obtain ⟨S,hS,hh⟩ := h x
  rw [← hh]
  exact quad_nn hS v

lemma Dominates.later (h : Dominates W g) (ha : 0 ≤ a) :
    Dominates (diffuse a W) (heat a g) := by
  intro v x
  have hh := heat_mono ha (h v) x
  rwa [heat_mul] at hh

def asBundle (M : Cube I → Mat R) : Bundle I R where
  J := R
  inst := inferInstance
  atX x := (M x).mulVecLin

omit [DecidableEq I] [Fintype I] in
lemma Positive.root (h : Positive W) :
    ∃ B : Cube I → Mat R, (∀ x, (B x).PosSemidef) ∧ (asBundle B).form = W := by
  classical
  choose S hs he using h
  choose B hb hh using fun x => has_root (hs x)
  refine ⟨B,hb,?_⟩
  funext v x
  rw [Bundle.form_eq,← he x v,← hh x,quad_sq (hb x).isHermitian]
  rfl

lemma Bundle.positive_tail (A : Bundle I R) (ha : a^2 ≤ 1) (L : ℝ) :
    Positive (A.tail a L) := by
  intro x
  obtain ⟨S,hs,hh⟩ := (A.dampen a).positive x
  obtain ⟨T,ht,hg⟩ := (A.cut a L).positive x
  have he (v) : quad (S-T) v = A.tail a L v x := by
    rw [quad_sub,hh,hg,Bundle.form,slice_dampen,Frame.mass_dampen _ _ ha]
    rfl
  refine ⟨S-T,psd_intro (hs.isHermitian.sub ht.isHermitian) ?_,he⟩
  intro v
  rw [he]
  exact (A.slice v).tail_nn _ _ ha _

end FixedHost.Rank.PSD
