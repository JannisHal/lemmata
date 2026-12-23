module
public import Lemmata.LogarithmicLinearOracleComplexity.Saddle

/-! Auxiliary oracle facts, including the infimal-convolution extension
and preservation of minimizers by the feasible method. -/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set
namespace Lemmata.LogarithmicLinearOracleComplexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {C : Set E} {f : E → ℝ} {G : ℝ}

omit [InnerProductSpace ℝ E] in
theorem Lip.continuous (hl : Lip f C G) (hg : 0 ≤ G) : ContinuousOn f C := by
  apply LipschitzOnWith.continuousOn (K := ⟨G,hg⟩)
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [Real.dist_eq, dist_eq_norm, abs_le]
  have h := hl y hy x hx
  rw [norm_sub_rev] at h
  change - (G*‖x-y‖) ≤ _ ∧ _ ≤ G*‖x-y‖
  constructor <;> linarith [hl x hx y hy]

/-- Existence is mathematical and gives no oracle-cost guarantee. -/
theorem convexExtension (hk : IsCompact C) (hne : C.Nonempty) (hf : ConvexOn ℝ C f)
    (hl : Lip f C G) (hg : 0 ≤ G) :
    ∃ F : E → ℝ, EqOn F f C ∧ Lip F univ G ∧ ConvexOn ℝ univ F ∧
      ∀ z, IsLeast ((fun x => f x + G*‖z-x‖) '' C) (F z) := by
  have ex (z : E) : ∃ x ∈ C, ∀ y ∈ C, f x + G*‖z-x‖ ≤ f y + G*‖z-y‖ := by
    obtain ⟨x,hx,hmin⟩ := hk.exists_isMinOn hne
      ((hl.continuous hg).add (show Continuous (fun y => G*‖z-y‖) by fun_prop).continuousOn)
    exact ⟨x,hx,fun _ hy => hmin hy⟩
  choose s hs hmin using ex
  let F := fun z => f (s z) + G*‖z-s z‖
  refine ⟨F,?_,?_,⟨convex_univ,?_⟩,?_⟩
  · intro x hx
    exact le_antisymm (by simpa [F] using hmin x x hx) (hl x hx _ (hs x))
  · intro x _ y _
    have h := norm_add_le (x-y) (y-s y)
    rw [sub_add_sub_cancel] at h
    unfold F
    linarith [hmin x _ (hs y), mul_le_mul_of_nonneg_left h hg]
  · intro x _ y _ a b ha hb hab
    have hmem := hf.1 (hs x) (hs y) ha hb hab
    have h := hmin (a • x + b • y) _ hmem
    have hconv := hf.2 (hs x) (hs y) ha hb hab
    have hn := norm_add_le (a • (x-s x)) (b • (y-s y))
    rw [norm_smul,norm_smul,Real.norm_of_nonneg ha,Real.norm_of_nonneg hb,
      smul_sub, smul_sub, sub_add_sub_comm] at hn
    simp only [F,smul_eq_mul] at hconv ⊢
    linarith [mul_le_mul_of_nonneg_left hn hg]
  · intro z
    refine ⟨⟨_,hs z,rfl⟩,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact hmin z y hy

theorem atomSupergradient {p q s t : E} (hs : Atom C p s) (ht : Atom C q t) :
    ⟪q,t⟫ ≤ ⟪p,s⟫ + ⟪s,q-p⟫ := by
  rw [real_inner_comm (q-p), inner_sub_left]
  linarith [ht.2 _ hs.1]

theorem zeroGradient {x : E} (h : Supports f C x 0) : ∀ a ∈ C, f x ≤ f a := by
  intro a ha
  simpa using h _ ha

theorem objectiveRetains {x z u g a : E} (hg : Supports f C x g)
    (hu : g = ‖g‖ • u) (hn : g ≠ 0) (ha : a ∈ C) (h : f a ≤ f x) :
    ⟪u,a-z⟫ ≤ max 0 ⟪u,x-z⟫ := by
  have h₁ := (hg _ ha).trans h
  rw [hu,real_inner_smul_left] at h₁
  apply le_trans _ (le_max_right _ _)
  apply le_of_mul_le_mul_left _ (norm_pos_iff.mpr hn)
  rw [inner_sub_right] at h₁
  rw [inner_sub_right,inner_sub_right]
  linarith

theorem supportRetains {p s z : E} (h : Atom C p s) (hm : 0 ≤ ⟪p,s-z⟫) :
    ∀ a ∈ C, 0 ≤ ⟪p,a-z⟫ := by
  intro a ha
  rw [inner_sub_right] at hm ⊢
  linarith [h.2 a ha]
end Lemmata.LogarithmicLinearOracleComplexity
