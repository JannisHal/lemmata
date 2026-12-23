module
public import Mathlib.Analysis.InnerProductSpace.Continuous
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Section 2. All oracle conditions are pointwise, so no uniqueness of answers is required. -/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set
namespace Lemmata.LogarithmicLinearOracleComplexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {C Y : Set E} {f : E → ℝ} {G : ℝ}

def Supports (f : E → ℝ) (Y : Set E) (x g : E) : Prop :=
  ∀ y ∈ Y, f x + ⟪g, y - x⟫ ≤ f y

def Atom (C : Set E) (p s : E) : Prop :=
  s ∈ C ∧ ∀ y ∈ C, ⟪p, s⟫ ≤ ⟪p, y⟫

def Lip (f : E → ℝ) (Y : Set E) (G : ℝ) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, f x ≤ f y + G * ‖x - y‖

theorem boundedSupports_lip (h : ∀ x ∈ C, ∃ g, Supports f C x g ∧ ‖g‖ ≤ G) :
    Lip f C G := by
  intro x hx y hy
  obtain ⟨g, hg, hn⟩ := h x hx
  have hb := (real_inner_le_norm g (x-y)).trans
    (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have hs := hg y hy
  rw [← neg_sub x y, inner_neg_right] at hs
  linarith

def radial (G : ℝ) (v : E) := (G / ‖v‖) • v

theorem radial_norm (hG : 0 ≤ G) (v : E) : ‖radial G v‖ ≤ G := by
  by_cases hv : v = 0
  · simpa [radial, hv]
  rw [radial, norm_smul, Real.norm_of_nonneg (div_nonneg hG (norm_nonneg _)),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]

theorem radial_inner (G : ℝ) (v : E) : ⟪radial G v, v⟫ = G * ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  rw [radial, real_inner_smul_left, real_inner_self_eq_norm_mul_norm,
    ← mul_assoc, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]

/-- A nearest point supplies a saddle pair even for a lower-dimensional C. -/
theorem projectionPair (hc : IsCompact C) (hne : C.Nonempty) (hC : Convex ℝ C)
    (hG : 0 ≤ G) (z : E) :
    ∃ s ∈ C, ‖s-z‖ = Metric.infDist z C ∧
      ∀ a ∈ C, G * ‖s-z‖ ≤ ⟪radial G (s-z), a-z⟫ := by
  obtain ⟨s, hs, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hc.isComplete hC z
  refine ⟨s, hs, ?_, ?_⟩
  · rw [norm_sub_rev, hmin, Metric.infDist_eq_iInf]
    simp only [dist_eq_norm]
  intro a ha
  have h := (norm_eq_iInf_iff_real_inner_le_zero hC hs).mp hmin a ha
  have h' : 0 ≤ ⟪radial G (s-z), a-s⟫ := by
    rw [radial, real_inner_smul_left]
    apply mul_nonneg (div_nonneg hG (norm_nonneg _))
    rwa [← neg_sub z s, inner_neg_left, neg_nonneg]
  rw [← sub_add_sub_cancel a s z, inner_add_right, radial_inner]
  exact le_add_of_nonneg_left h'

def phi (f : E → ℝ) (C : Set E) (z p : E) :=
  f z + sInf ((fun s => ⟪p, s - z⟫) '' C)

/-- Exact penalty, pointwise identity with attainment. -/
theorem exactPenalty (hc : IsCompact C) (hne : C.Nonempty) (hC : Convex ℝ C)
    (hG : 0 ≤ G) (f : E → ℝ) (z : E) :
    IsGreatest (phi f C z '' {p | ‖p‖ ≤ G}) (f z + G * Metric.infDist z C) := by
  obtain ⟨s, hs, hd, hp⟩ := projectionPair hc hne hC hG z
  rw [← hd]
  have upper (p : E) (hn : ‖p‖ ≤ G) : phi f C z p ≤ f z + G * ‖s-z‖ := by
    have hk : IsCompact ((fun a => ⟪p, a-z⟫) '' C) := hc.image (by fun_prop)
    exact add_le_add_right ((csInf_le hk.bddBelow (mem_image_of_mem _ hs)).trans
      ((real_inner_le_norm p (s-z)).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))) _
  constructor
  · refine ⟨_, radial_norm hG (s-z), le_antisymm (upper _ (radial_norm hG _)) ?_⟩
    apply add_le_add_right
    apply le_csInf (hne.image _)
    rintro _ ⟨a, ha, rfl⟩
    exact hp a ha
  · rintro _ ⟨p, h, rfl⟩
    exact upper p h

theorem optimum (hc : IsCompact C) (hne : C.Nonempty) (hC : Convex ℝ C)
    (hG : 0 ≤ G) (hCY : C ⊆ Y) (hl : Lip f Y G)
    {x : E} (hx : x ∈ C) (hmin : ∀ s ∈ C, f x ≤ f s) :
    IsLeast ((fun z => sSup (phi f C z '' {p | ‖p‖ ≤ G})) '' Y) (f x) := by
  constructor
  · refine ⟨x, hCY hx, ?_⟩
    simp [(exactPenalty hc hne hC hG f x).csSup_eq, Metric.infDist_zero_of_mem hx]
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨s, hs, hd, _⟩ := projectionPair hc hne hC hG z
    dsimp only
    rw [(exactPenalty hc hne hC hG f z).csSup_eq, ← hd]
    exact (hmin s hs).trans (hl s (hCY hs) z hz)

theorem monotoneOperator {z z' p p' s s' g g' : E}
    (hz : z ∈ Y) (hz' : z' ∈ Y) (hg : Supports f Y z g) (hg' : Supports f Y z' g')
    (hs : Atom C p s) (hs' : Atom C p' s') :
    0 ≤ ⟪(g-p)-(g'-p'), z-z'⟫ + ⟪(z-s)-(z'-s'), p-p'⟫ := by
  rw [real_inner_comm (p-p')]
  have h := hg z' hz'
  have h' := hg' z hz
  simp only [inner_sub_left, inner_sub_right] at h h' ⊢
  linarith [hs.2 s' hs'.1, hs'.2 s hs.1]

theorem earlyStop {z p s g : E} (hCY : C ⊆ Y) (hg : Supports f Y z g)
    (hs : Atom C p s) (h₁ : g-p = 0) (h₂ : z-s = 0) :
    ∀ x ∈ C, f s ≤ f x := by
  obtain rfl := sub_eq_zero.mp h₁
  obtain rfl := sub_eq_zero.mp h₂
  intro x hx
  have h := hg x (hCY hx)
  rw [inner_sub_right] at h
  linarith [hs.2 x hx]

end Lemmata.LogarithmicLinearOracleComplexity
