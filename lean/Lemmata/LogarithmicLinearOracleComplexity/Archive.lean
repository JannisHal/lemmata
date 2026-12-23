module
public import Lemmata.LogarithmicLinearOracleComplexity.Saddle
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Analysis.Convex.Topology

/-! Section 3. Polar inequalities avoid taking suprema on empty sets. -/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set
namespace Lemmata.LogarithmicLinearOracleComplexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A X S : Set E} {z p q : E} {α δ : ℝ}

def body (X : Set E) (δ : ℝ) :=
  convexHull ℝ ({v | ∃ x ∈ X, ∃ y ∈ X, v = x-y} ∪ {v | ‖v‖ ≤ δ})

def PolarBound (S : Set E) (p : E) (r : ℝ) := ∀ v ∈ S, ⟪p,v⟫ ≤ r

/-- Sublevel version of the support identity W = max(width, δ‖p‖). -/
theorem width {r : ℝ} (hd : 0 ≤ δ) :
    PolarBound (body X δ) p r ↔
    (∀ x ∈ X, ∀ y ∈ X, ⟪p,x-y⟫ ≤ r) ∧ δ * ‖p‖ ≤ r := by
  constructor
  · intro h
    refine ⟨fun x hx y hy => h _ (subset_convexHull ℝ _ (.inl ⟨x,hx,y,hy,rfl⟩)), ?_⟩
    rw [← radial_inner δ p, real_inner_comm]
    exact h _ (subset_convexHull ℝ _ (.inr (radial_norm hd p)))
  · rintro ⟨h,h'⟩
    have hc : Convex ℝ {v : E | ⟪p,v⟫ ≤ r} := by
      intro x hx y hy a b ha hb hab
      change ⟪p,x⟫ ≤ r at hx
      change ⟪p,y⟫ ≤ r at hy
      change ⟪p,a • x + b • y⟫ ≤ r
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      exact (add_le_add (mul_le_mul_of_nonneg_left hx ha)
        (mul_le_mul_of_nonneg_left hy hb)).trans (by rw [← add_mul, hab, one_mul])
    change body X δ ⊆ {v : E | ⟪p,v⟫ ≤ r}
    apply convexHull_min _ hc
    rintro v (⟨x,hx,y,hy,rfl⟩|hv)
    · exact h x hx y hy
    · exact (real_inner_le_norm p v).trans
        ((mul_le_mul_of_nonneg_left hv (norm_nonneg p)).trans (by rwa [mul_comm]))

def directions (S A : Set E) (z : E) (m : ℝ) :=
  {p | PolarBound S p 1 ∧ ∀ a ∈ A, m ≤ ⟪p,a-z⟫}

/-- Appendix B, archive alternative. S may be any compact convex body containing zero. -/
theorem strictAlternative [CompleteSpace E] (hA : A.Finite) (hs : IsCompact S)
    (hc : Convex ℝ S) (h0 : (0:E) ∈ S) (ha : 0 < α) (z : E) :
    (∃ x ∈ convexHull ℝ A, ∃ v ∈ S, x = z + α • v) ∨
    (∃ p, PolarBound S p 1 ∧ ∀ a ∈ A, α < ⟪p,a-z⟫) := by
  by_cases hd : Disjoint ((fun v => z + α • v) '' S) (convexHull ℝ A)
  · right
    obtain ⟨l,u,t,hu,hut,ht⟩ := geometric_hahn_banach_compact_closed
      (hc.affinity z α) (hs.image (by fun_prop)) (convex_convexHull ℝ A)
      (hA.isClosed_convexHull ℝ) hd
    have hpos : 0 < u - l z := sub_pos.mpr (by simpa using hu _ ⟨0,h0,rfl⟩)
    refine ⟨(α / (u-l z)) • ((InnerProductSpace.toDual ℝ E).symm l), ?_, ?_⟩
    · intro v hv
      have h := hu _ ⟨v,hv,rfl⟩
      simp only [map_add, map_smul, smul_eq_mul] at h
      rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, div_mul_eq_mul_div,
        div_le_iff₀ hpos]
      linarith
    · intro a ha'
      have h := ht a (subset_convexHull ℝ A ha')
      rw [real_inner_smul_left, InnerProductSpace.toDual_symm_apply, map_sub,
        div_mul_eq_mul_div, lt_div_iff₀ hpos]
      exact mul_lt_mul_of_pos_left (by linarith) ha
  · obtain ⟨x, ⟨v,hv,rfl⟩, hx⟩ := not_disjoint_iff.mp hd
    exact .inl ⟨_,hx,v,hv,rfl⟩

/-- Appendix B, archive alternative. S may be any compact convex body containing zero. -/
theorem archiveAlternative [CompleteSpace E] (hA : A.Finite) (hs : IsCompact S)
    (hc : Convex ℝ S) (h0 : (0:E) ∈ S) (ha : 0 < α) (z : E) :
    (∃ x ∈ convexHull ℝ A, ∃ v ∈ S, x = z + α • v) ∨
    (directions S A z α).Nonempty := by
  rcases strictAlternative hA hs hc h0 ha z with h|⟨p,hp,h⟩
  · exact .inl h
  · exact .inr ⟨p,hp,fun a ha => (h a ha).le⟩

theorem nearOffset {r : ℝ} (ha : 0 ≤ α) (hw : PolarBound S p r)
    {x : E} (hx : ∃ v ∈ S, x = z + α • v) : ⟪p,x-z⟫ ≤ α*r := by
  obtain ⟨v,hv,rfl⟩ := hx
  rw [add_sub_cancel_left, real_inner_smul_right]
  exact mul_le_mul_of_nonneg_left (hw v hv) ha

theorem homothety (ha : 0 ≤ α) (ha' : α ≤ 1) (hp : p ∈ directions S A z α)
    (hq : q ∈ directions S A z (-1)) :
    (1-α/4) • p + (α/4) • q ∈ directions S A z (α/2) := by
  constructor
  · intro v hv
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [hp.1 v hv, hq.1 v hv, mul_nonneg (by linarith : 0 ≤ 1-α/4)
      (sub_nonneg.mpr (hp.1 v hv)), mul_nonneg ha (sub_nonneg.mpr (hq.1 v hv))]
  · intro a h
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    nlinarith [mul_le_mul_of_nonneg_left (hp.2 a h) (by linarith : 0 ≤ 1-α/4),
      mul_le_mul_of_nonneg_left (hq.2 a h) ha]

/-- Recenter after a primal cut. k = d/β. The width hypothesis is used
only at the current q. -/
theorem growth {X' : Set E} {z' : E} {k : ℝ} (hk : 1 ≤ k)
    (hz : z ∈ X) (hz' : z' ∈ X) (hd : 0 ≤ δ)
    (hq : q ∈ directions (body X' δ) A z' (-1))
    (hw : ∀ x ∈ X, ∀ y ∈ X, ⟪q,x-y⟫ ≤ k) :
    (1+k)⁻¹ • q ∈ directions (body X δ) A z (-1) := by
  have ht : 0 < 1+k := by linarith
  constructor
  · have hb := (width hd).mpr ⟨hw, ((width hd).mp hq.1).2.trans hk⟩
    intro v hv
    rw [real_inner_smul_left, inv_mul_le_iff₀ ht]
    linarith [hb v hv]
  · intro a h
    rw [real_inner_smul_left, le_inv_mul_iff₀ ht, inner_sub_right]
    have h₁ := hw z hz z' hz'
    have h₂ := hq.2 a h
    rw [inner_sub_right] at h₁ h₂
    linarith

theorem halveGrowth (hd : 0 ≤ δ) (hq : q ∈ directions (body X (δ/2)) A z (-1)) :
    (2:ℝ)⁻¹ • q ∈ directions (body X δ) A z (-1) := by
  have h := (width (show 0 ≤ δ/2 by positivity)).mp hq.1
  constructor
  · have hb : PolarBound (body X δ) q 2 :=
      (width hd).mpr ⟨fun x hx y hy => (h.1 x hx y hy).trans (by norm_num), by linarith [h.2]⟩
    intro v hv
    rw [real_inner_smul_left]
    linarith [hb v hv]
  · intro a ha
    rw [real_inner_smul_left]
    linarith [hq.2 a ha]
end Lemmata.LogarithmicLinearOracleComplexity
