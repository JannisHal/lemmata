module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Cone
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

/-! Finite PSD extension on the span of the given columns. This
argument does not require the feasible slice to have an interior. -/
variable {Y R : Type} [Fintype Y] [Fintype R]

def mix (C : Y → Mat R) : (Y → ℝ) →ₗ[ℝ] Mat R where
  toFun a := ∑ y, a y • C y
  map_add' a b := by simp [add_smul,sum_add_distrib]
  map_smul' t a := by simp [smul_sum,smul_smul]

variable {C : Y → Mat R}

omit [Fintype R] in
lemma mix_eq (C : Y → Mat R) (a : Y → ℝ) : mix C a = ∑ y, a y • C y := rfl

omit [Fintype R] in
lemma mix_one [DecidableEq Y] (C : Y → Mat R) (y : Y) : mix C (Pi.single y 1) = C y := by
  simp [mix_eq,Pi.single_apply,ite_smul]

omit [Fintype R] in
lemma mix_total (C : Y → Mat R) : mix C (fun _ => 1) = ∑ y, C y := by simp [mix_eq]

omit [Fintype R] in
lemma mix_sym (hc : ∀ y, (C y).PosSemidef) (a : Y → ℝ) : (mix C a).IsHermitian := by
  rw [IsHermitian,mix_eq,conjTranspose_sum]
  exact sum_congr rfl fun y _ => ((hc y).isHermitian.smul (k := a y) (star_trivial _)).eq

lemma quad_sum (C : Y → Mat R) (w : Vec R) :
    quad (∑ y, C y) w = ∑ y, quad (C y) w := by
  simp only [quad,sum_mulVec,dotProduct_sum]

lemma total_psd (hc : ∀ y, (C y).PosSemidef) : (∑ y, C y).PosSemidef := by
  have hh := mix_sym hc (fun _ => 1)
  rw [mix_total] at hh
  refine psd_intro hh (fun v => ?_)
  rw [quad_sum]
  exact sum_nonneg fun y _ => quad_nn (hc y) v

lemma mix_kernel (hc : ∀ y, (C y).PosSemidef) (a : Y → ℝ) (v : Vec R)
    (hv : (∑ y, C y) *ᵥ v = 0) : mix C a *ᵥ v = 0 := by
  have he : (∑ y, quad (C y) v) = 0 := by rw [← quad_sum,quad,hv,dotProduct_zero]
  have hh (y) : C y *ᵥ v = 0 := by
    refine (quad_zero (hc y) v).mp (le_antisymm ?_ (quad_nn (hc y) v))
    exact (single_le_sum (f := fun z => quad (C z) v) (fun z _ => quad_nn (hc z) v)
      (mem_univ y)).trans he.le
  simp [mix_eq,sum_mulVec,smul_mulVec,hh]

theorem extend_psd (hc : ∀ y, (C y).PosSemidef) (f : (Y → ℝ) →ₗ[ℝ] ℝ)
    (hf : ∀ a, (mix C a).PosSemidef → 0 ≤ f a) :
    ∃ T : Mat R, T.PosSemidef ∧ ∀ a, f a = pair T (mix C a) := by
  classical
  obtain ⟨B,hb,he⟩ := has_root (total_psd hc)
  have hk (a : Y → ℝ) (v : Vec R) (hv : B *ᵥ v = 0) : mix C a *ᵥ v = 0 := by
    apply mix_kernel hc
    rw [← he,← mulVec_mulVec,hv,mulVec_zero]
  have h (a) (ha : mix C a ∈ onRange B) : 0 ≤ f a :=
    hf a (full_test hb.isHermitian (mix_sym hc a) (hk a) ha)
  have hu (M : Mat R) : ∃ a : Y → ℝ, mix C a + M ∈ onRange B := by
    obtain ⟨t,ht⟩ := spans hb.isHermitian M
    refine ⟨t • (fun _ => 1),?_⟩
    rwa [map_smul,mix_total,← he]
  obtain ⟨g,hg,hg'⟩ := positive_extension _ _ _ h hu
  obtain ⟨T,ht,hT⟩ := cone_dual _ _ hg'
  exact ⟨T,ht,fun a => (hg a).symm.trans (hT _)⟩

end FixedHost.Rank.PSD
