module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Quadratic
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

/-!
Quadratic correction without a polar decomposition. Write S for the
target, M for the current square, E=S−M and U=S+θI, θ=γ/δ.
Solve UY=S and UX=E, then apply the augmented square to (I+X/2)Y.
All estimates hold in every direction and need no inverse.
-/

variable {R J : Type} [Fintype R] [Fintype J] {S U E : Mat R}
  {δ θ : ℝ} {v z w : Vec R}

lemma transfer (hS : S.PosSemidef) (hU : U.PosSemidef) (hθ : 0 ≤ θ)
    (hu : ∀ a, quad U a = quad S a + θ*norm2 a)
    (hz : U *ᵥ z = S *ᵥ v) :
    quad U z ≤ quad S v ∧ quad S v - quad U z ≤ θ * norm2 v ∧
      quad U (z-v) ≤ θ * norm2 v := by
  have he : quad U z ≤ quad S v := by
    refine le_trans (relative hS zero_lt_one ?_ hz) (by rw [one_mul])
    intro a
    rw [hu,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg hθ (norm2_nn a))
  have hh : quad U (z-v) = quad U z - quad S v + θ * norm2 v := by
    rw [expand_sub hU.isHermitian,exchange hU.isHermitian,hz,hu v]
    unfold quad
    ring
  exact ⟨he,by linarith [quad_nn hU (z-v)],by linarith⟩

lemma newton (hE : E.PosSemidef) (hU : U.PosSemidef)
    (hδ : 0 < δ) (hδ' : δ ≤ 1) (he : ∀ v, quad E v ≤ δ * quad U v)
    (hw : U *ᵥ w = E *ᵥ z) :
    let a := z + (1/2:ℝ) • w
    (quad U a - quad E a ≤ quad U z) ∧
    (quad U z - (quad U a - quad E a) ≤ δ^2 * quad U z) ∧
    quad U w ≤ δ^2 * quad U z := by
  have hh : quad U z - (quad U (z+(1/2:ℝ) • w) - quad E (z+(1/2:ℝ) • w)) =
      3/4 * quad U w + 1/4 * quad E w := by
    rw [expand_add hU.isHermitian,expand_add hE.isHermitian,exchange hE.isHermitian z w]
    unfold quad
    rw [hw]
    ring
  have hs := relative_sq hE hδ he hw
  have ht := (he w).trans (mul_le_of_le_one_left (quad_nn hU w) hδ')
  exact ⟨by linarith [quad_nn hU w,quad_nn hE w],by linarith,hs⟩

def stack (A : Vec R →ₗ[ℝ] Vec J) (θ : ℝ) : Vec R →ₗ[ℝ] Vec (J ⊕ R) where
  toFun v := Sum.elim (A v) (√θ • v)
  map_add' v w := by funext i; cases i <;> simp [smul_add]
  map_smul' t v := by
    funext i
    cases i <;> simp [smul_comm (√θ) t]

lemma stack_norm (A : Vec R →ₗ[ℝ] Vec J) (hθ : 0 ≤ θ) (v : Vec R) :
    norm2 (stack A θ v) = norm2 (A v) + θ*norm2 v := by
  change norm2 (Sum.elim (A v) (√θ • v)) = _
  rw [norm2_pair,norm2_smul,Real.sq_sqrt hθ]

lemma stack_diff (A : Vec R →ₗ[ℝ] Vec J) (hθ : 0 ≤ θ) (v : Vec R) :
    norm2 (stack A θ v - stack A 0 v) = θ*norm2 v := by
  have he : stack A θ v - stack A 0 v = Sum.elim (0 : Vec J) (√θ • v) := by
    funext i
    cases i <;> simp [stack]
  rw [he,norm2_pair,norm2_smul,Real.sq_sqrt hθ,norm2_zero,zero_add]

lemma move (A : Vec R →ₗ[ℝ] Vec J) (hθ : 0 ≤ θ)
    (ha : ∀ u, norm2 (stack A θ u) ≤ quad U u)
    (hz : quad U (z-v) ≤ θ * norm2 v)
    (hw : quad U w ≤ δ^2 * quad S v) :
    norm2 (stack A θ (z+(1/2:ℝ) • w) - stack A 0 v) ≤
      δ^2/2 * quad S v + 8*θ*norm2 v := by
  let B := stack A θ
  have hd : B (z+(1/2:ℝ) • w) - stack A 0 v =
      (1/2:ℝ) • B w + (B (z-v) + (B v - stack A 0 v)) := by
    rw [map_add,map_smul,map_sub]
    abel
  rw [hd]
  refine (norm2_add _ _).trans ?_
  rw [norm2_smul]
  have h := norm2_add (B (z-v)) (B v - stack A 0 v)
  rw [show norm2 (B v - stack A 0 v) = _ from stack_diff A hθ v] at h
  have h1 : norm2 (B w) ≤ δ^2 * quad S v := (ha _).trans hw
  have h2 : norm2 (B (z-v)) ≤ θ * norm2 v := (ha _).trans hz
  linarith

lemma representation (A : Vec R →ₗ[ℝ] Vec J) :
    ∃ M : Mat R, M.PosSemidef ∧ ∀ v, quad M v = norm2 (A v) := by
  classical
  obtain ⟨hm,he⟩ := gram (LinearMap.toMatrix' A)
  exact ⟨_,hm,fun v => by rw [he,LinearMap.toMatrix'_mulVec]⟩

theorem correct_square (A : Vec R →ₗ[ℝ] Vec J) (hS : S.PosSemidef)
    {γ : ℝ} (hg : 0 ≤ γ) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hu : ∀ v, norm2 (A v) ≤ quad S v)
    (he : ∀ v, quad S v - norm2 (A v) ≤ δ * quad S v + γ*norm2 v) :
    ∃ V : Vec R →ₗ[ℝ] Vec (J ⊕ R), ∀ v,
      norm2 (V v) ≤ quad S v ∧
      quad S v - norm2 (V v) ≤ δ^2 * quad S v + (γ/δ)*norm2 v ∧
      norm2 (V v - stack A 0 v) ≤ δ^2/2 * quad S v + 8*(γ/δ)*norm2 v := by
  classical
  obtain ⟨M,hM,hm⟩ := representation A
  let θ := γ/δ
  have hθ : 0 ≤ θ := div_nonneg hg hδ.le
  let E := S - M
  let U := S + θ • (1 : Mat R)
  have heq (v) : quad E v = quad S v - norm2 (A v) := by rw [quad_sub,hm]
  have huq (v) : quad U v = quad S v + θ*norm2 v := quad_shift _ _ _
  have hE := psd_intro (hS.isHermitian.sub hM.isHermitian)
    (fun v => by rw [heq]; exact sub_nonneg.mpr (hu v))
  have hU : U.PosSemidef := by
    refine psd_intro ?_ (fun v => ?_)
    · unfold U
      rw [IsHermitian,conjTranspose_add,hS.isHermitian.eq]
      simp
    rw [huq]
    exact add_nonneg (quad_nn hS v) (mul_nonneg hθ (norm2_nn v))
  have h1 (v) : quad E v ≤ δ * quad U v := by
    rw [heq,huq,mul_add,← mul_assoc,show δ*θ = γ by unfold θ; field_simp]
    exact he v
  have h2 (v) : quad S v ≤ 1 * quad U v := by
    rw [one_mul,huq]
    exact le_add_of_nonneg_right (mul_nonneg hθ (norm2_nn v))
  obtain ⟨X,hX⟩ := solve hU hE h1
  obtain ⟨Y,hY⟩ := solve hU hS h2
  let V := (stack A θ).comp (Y + (1/2:ℝ) • (X.comp Y))
  have hv (v) : norm2 (stack A θ v) = quad U v - quad E v := by
    rw [stack_norm _ hθ,huq,heq]
    ring
  refine ⟨V,fun v => ?_⟩
  have ⟨hz,hz',hz''⟩ := transfer hS hU hθ huq (hY v)
  have ⟨ha,hb,hc⟩ := newton hE hU hδ hδ' h1 (hX (Y v))
  have he' : norm2 (V v) = quad U (Y v + (1/2:ℝ) • X (Y v)) -
      quad E (Y v + (1/2:ℝ) • X (Y v)) := hv _
  have hh := mul_le_mul_of_nonneg_left hz (sq_nonneg δ)
  refine ⟨he'.le.trans (ha.trans hz),?_,?_⟩
  · change quad S v - norm2 (V v) ≤ δ^2 * quad S v + θ * norm2 v
    linarith
  · exact move A hθ (fun u => (hv u).le.trans (sub_le_self _ (quad_nn hE _))) hz''
      (hc.trans hh)

end FixedHost.Rank.PSD
