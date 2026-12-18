module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Nonnegative
public import Mathlib.Analysis.Convex.Cone.Extension
public import Mathlib.Algebra.Order.Pi
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.FieldSimp
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators
/-!
Factoring a linear functional through the range of a map and extending
positively. The first lemma works for a general pointed cone. The second
specializes to a finite orthant with a point positive in every coordinate.
-/
variable {D E : Type} [AddCommGroup D] [Module ℝ D] [AddCommGroup E] [Module ℝ E]

lemma positive_extension (K : PointedCone ℝ E) (A : D →ₗ[ℝ] E) (f : D →ₗ[ℝ] ℝ)
    (h : ∀ a, A a ∈ K → 0 ≤ f a) (hspan : ∀ y, ∃ a : D, A a + y ∈ K) :
    ∃ g : E →ₗ[ℝ] ℝ, (∀ a, g (A a) = f a) ∧ (∀ y ∈ K, 0 ≤ g y) := by
  have hs : Function.Surjective A.rangeRestrict := by
    rintro ⟨z,a,rfl⟩
    exact ⟨a,rfl⟩
  have hk : LinearMap.ker A.rangeRestrict ≤ LinearMap.ker f := by
    intro a ha
    rw [LinearMap.mem_ker] at ha ⊢
    have hz : A a = 0 := congrArg Subtype.val ha
    have hp := h a (by rw [hz]; exact K.zero_mem)
    have hm := h (-a) (by rw [map_neg,hz,neg_zero]; exact K.zero_mem)
    rw [map_neg] at hm
    linarith
  let F : E →ₗ.[ℝ] ℝ :=
    ⟨LinearMap.range A,LinearMap.liftOfSurjective hs ⟨f,hk⟩⟩
  have he : ∀ a, F (A.rangeRestrict a) = f a := fun _ =>
    LinearMap.equivOfSurjective_apply hs hk
  have hp : ∀ x : F.domain, (x : E) ∈ K → 0 ≤ F x := by
    intro x hx
    obtain ⟨a,rfl⟩ := hs x
    rw [he]
    exact h a hx
  have hd : ∀ y, ∃ x : F.domain, (x : E) + y ∈ K := by
    intro y
    obtain ⟨a,ha⟩ := hspan y
    exact ⟨A.rangeRestrict a,ha⟩
  obtain ⟨g,hg,hg'⟩ := riesz_extension K F hp hd
  exact ⟨g,fun a => (hg (A.rangeRestrict a)).trans (he a),hg'⟩

variable {R : Type} [Fintype R]

lemma orthant_factor (A : D →ₗ[ℝ] (R → ℝ)) (f : D →ₗ[ℝ] ℝ)
    (h : ∀ a, (∀ r, 0 ≤ A a r) → 0 ≤ f a)
    (u : D) (hu : ∀ r, 0 < A u r) :
    ∃ w : R → ℝ, (∀ r, 0 ≤ w r) ∧ ∀ a, f a = ∑ r, w r * A a r := by
  classical
  let K := PointedCone.positive ℝ (R → ℝ)
  have hd : ∀ y, ∃ a, A a + y ∈ K := by
    intro y
    let t := ∑ r, |-y r / A u r|
    refine ⟨t • u,?_⟩
    change 0 ≤ A (t • u) + y
    rw [map_smul]
    intro i
    have hl : -y i / A u i ≤ t :=
      (le_abs_self _).trans (single_le_sum (f := fun r => |-y r / A u r|)
        (fun _ _ => abs_nonneg _) (mem_univ _))
    have ht := (div_le_iff₀ (hu i)).mp hl
    change 0 ≤ t * A u i + y i
    linarith
  obtain ⟨g,hg,hp⟩ := positive_extension K A f (fun a ha => h a ha) hd
  let e := fun i : R => (Pi.single i (1:ℝ) : R → ℝ)
  refine ⟨fun i => g (e i),?_,?_⟩
  · intro i
    apply hp
    change 0 ≤ e i
    intro j
    simp [e,Pi.single_apply]
    split <;> simp
  · intro a
    have hw : (∑ i, (A a i) • e i) = A a := by
      funext j
      simp [Finset.sum_apply,e,Pi.single_apply]
    rw [← hg,← hw,map_sum]
    refine sum_congr rfl ?_
    intro i _
    rw [map_smul,smul_eq_mul,hw,mul_comm]

end FixedHost.Rank
