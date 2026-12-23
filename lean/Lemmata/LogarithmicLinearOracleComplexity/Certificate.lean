module
public import Lemmata.LogarithmicLinearOracleComplexity.Archive

/-! Section 3, the LP and the common ball of a finite prefix. -/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set
namespace Lemmata.LogarithmicLinearOracleComplexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {C : Set E} {f : E → ℝ} {D G α δ r : ℝ}

/-- The LP is specified by its epigraph, including every recorded support.
box is the smaller box. The first coordinate of each pair in eval is
a query point, the second is its returned gradient. -/
structure History (E : Type*) where
  box : Set E
  eval : Set (E × E)
  lmo : Set (E × E)
  x₀ : E
  g₀ : E

namespace History
variable (h : History E)

def outer := {y ∈ h.box | ∀ ps ∈ h.lmo, 0 ≤ ⟪ps.1,y-ps.2⟫}

def epi (f : E → ℝ) (y : E) (t : ℝ) : Prop :=
  y ∈ h.outer ∧ ∀ xg ∈ h.eval, f xg.1 + ⟪xg.2, y-xg.1⟫ ≤ t

def bound (f : E → ℝ) (D t : ℝ) := max (f h.x₀ - D*‖h.g₀‖) t

def gap (f : E → ℝ) (D : ℝ) (x : E) (t : ℝ) := f x - h.bound f D t

structure Valid (C : Set E) (f : E → ℝ) (D G : ℝ) : Prop where
  box_mem : C ⊆ h.box
  init : (h.x₀,h.g₀) ∈ h.eval
  diam : ∀ x ∈ C, ‖h.x₀ - x‖ ≤ D
  fo : ∀ xg ∈ h.eval, xg.1 ∈ C ∧ Supports f C xg.1 xg.2 ∧ ‖xg.2‖ ≤ G
  lmo : ∀ ps ∈ h.lmo, Atom C ps.1 ps.2
  mixture : ∀ xg ∈ h.eval, xg.1 ∈ convexHull ℝ (insert h.x₀ (Prod.snd '' h.lmo))

structure Solution (f : E → ℝ) (x y : E) (t : ℝ) : Prop where
  best : ∃ g, (x,g) ∈ h.eval
  least : ∀ xg ∈ h.eval, f x ≤ f xg.1
  feasible : h.epi f y t
  optimal : ∀ z u, h.epi f z u → t ≤ u

variable {h} {x y : E} {t : ℝ}

theorem certificate (v : h.Valid C f D G) (s : h.Solution f x y t) {a : E} (ha : a ∈ C) :
    x ∈ C ∧ x ∈ convexHull ℝ (insert h.x₀ (Prod.snd '' h.lmo)) ∧
    f x - f a ≤ h.gap f D x t ∧ h.gap f D x t ≤ D*G := by
  obtain ⟨g,hg⟩ := s.best
  refine ⟨(v.fo _ hg).1, v.mixture _ hg, ?_⟩
  have ht : t ≤ f a := by
    refine s.optimal a _ ⟨⟨v.box_mem ha, ?_⟩, ?_⟩
    · intro ps hp
      rw [inner_sub_right]
      exact sub_nonneg.mpr ((v.lmo ps hp).2 a ha)
    · exact fun xg hxg => (v.fo xg hxg).2.1 a ha
  have h₀ : f h.x₀ + ⟪h.g₀,a-h.x₀⟫ ≤ f a := (v.fo _ v.init).2.1 a ha
  rw [← neg_sub, inner_neg_right] at h₀
  have hD := v.diam a ha
  have hb := (real_inner_le_norm h.g₀ (h.x₀-a)).trans
    (mul_le_mul_of_nonneg_left hD (norm_nonneg _))
  have hinit : f x ≤ f h.x₀ := s.least _ v.init
  have hnorm : ‖h.g₀‖ ≤ G := (v.fo _ v.init).2.2
  unfold gap bound
  constructor
  · exact sub_le_sub_left (max_le (by linarith) ht) _
  · have hn := mul_le_mul_of_nonneg_left hnorm ((norm_nonneg _).trans hD)
    linarith [le_max_left (f h.x₀ - D*‖h.g₀‖) t]

theorem gap_mono {h' : History E} {x' y' : E} {t' : ℝ}
    (s : h.Solution f x y t) (s' : h'.Solution f x' y' t')
    (he : h.eval ⊆ h'.eval) (ho : h'.outer ⊆ h.outer)
    (hi : h'.x₀ = h.x₀) (hg : h'.g₀ = h.g₀) :
    h'.gap f D x' t' ≤ h.gap f D x t := by
  obtain ⟨g,hg'⟩ := s.best
  have hl : t ≤ t' := s.optimal y' t' ⟨ho s'.feasible.1,
    fun xg hm => s'.feasible.2 xg (he hm)⟩
  unfold gap bound
  rw [hi,hg]
  exact sub_le_sub (s'.least _ (he hg')) (max_le_max le_rfl hl)

theorem slack (s : h.Solution f x y t) {a g : E} (ha : (a,g) ∈ h.eval) :
    h.gap f D x t ≤ ⟪g,a-y⟫ := by
  have hu : f x ≤ f a := s.least _ ha
  have hb : f a + ⟪g,y-a⟫ ≤ t := s.feasible.2 _ ha
  rw [← neg_sub, inner_neg_right] at hb
  unfold gap bound
  linarith [le_max_right (f h.x₀ - D*‖h.g₀‖) t]

/-- Every branch is indexed by the final history, so even failed LMO
tests remain in the LP. A nonzero g is represented by ‖g‖ • u. -/
inductive Step (h : History E) (α : ℝ) : Set E → ℝ → Set E → ℝ → Prop
  | objective {X δ z a g u} (rec : (a,g) ∈ h.eval) (hu : ‖u‖ = 1)
      (hg : g = ‖g‖ • u) :
      Step h α X δ {b ∈ X | ⟪u,b-z⟫ ≤ max 0 ⟪u,a-z⟫} δ
  | support {X δ z p a} (rec : (p,a) ∈ h.lmo) (hp : δ*‖p‖ ≤ 1)
      (margin : α/2 ≤ ⟪p,a-z⟫) :
      Step h α X δ {b ∈ X | 0 ≤ ⟪p,b-z⟫} δ
  | halve {X δ z a g u w} (rec : (a,g) ∈ h.eval) (hg : g = ‖g‖ • u)
      (thin : ∀ b ∈ X, ⟪u,z-b⟫ ≤ w) (hw : w < δ) (offset : ⟪u,a-z⟫ ≤ α*δ) :
      Step h α X δ X (δ/2)
  | failed {X δ} : Step h α X δ X δ

def protectedBall (y : E) (α r : ℝ) (X : Set E) (δ : ℝ) :=
  r ≤ δ ∧ ∀ b : E, ‖b-y‖ ≤ α*r/2 → b ∈ X

theorem normalizedSlack (v : h.Valid C f D G) (s : h.Solution f x y t)
    (hr : 0 < r) (hG : 0 < G) (he : 4*r*G ≤ h.gap f D x t)
    {a g u : E} (ha : (a,g) ∈ h.eval) (hg : g = ‖g‖ • u) :
    4*r ≤ ⟪u,a-y⟫ := by
  have hs := he.trans (slack s ha)
  conv_rhs at hs => rw [hg, real_inner_smul_left]
  have hn : ‖g‖ ≤ G := (v.fo _ ha).2.2
  have hpos : 0 < ‖g‖ := by
    by_contra! h
    have hz := le_antisymm h (norm_nonneg g)
    rw [hz, zero_mul] at hs
    exact (not_lt.mpr hs) (by positivity)
  apply le_of_mul_le_mul_left _ hpos
  nlinarith

theorem preserve (v : h.Valid C f D G) (s : h.Solution f x y t)
    (hr : 0 < r) (hG : 0 < G) (he : 4*r*G ≤ h.gap f D x t)
    (ha : 0 < α) (ha' : α ≤ 1) {X X' : Set E} {δ' : ℝ}
    (step : h.Step α X δ X' δ') (old : protectedBall y α r X δ) :
    protectedBall y α r X' δ' := by
  have hd := hr.trans_le old.1
  cases step with
  | failed => exact old
  | @halve z a g u w rec hg thin hw offset =>
    have hy := old.2 y (by rw [sub_self,norm_zero]; positivity)
    have h₁ := thin y hy
    have h₂ := normalizedSlack v s hr hG he rec hg
    rw [inner_sub_right] at h₁ h₂ offset
    exact ⟨by nlinarith, old.2⟩
  | @objective z a g u rec hu hg =>
    refine ⟨old.1, fun b hb => ⟨old.2 b hb, ?_⟩⟩
    have h₁ := normalizedSlack v s hr hG he rec hg
    have h₂ := real_inner_le_norm u (b-y)
    rw [hu, one_mul, inner_sub_right] at h₂
    apply le_trans _ (le_max_right _ _)
    rw [inner_sub_right] at h₁
    rw [inner_sub_right, inner_sub_right]
    nlinarith
  | @support z p a rec hp margin =>
    refine ⟨old.1, fun b hb => ⟨old.2 b hb, ?_⟩⟩
    have h₁ : 0 ≤ ⟪p,y-a⟫ := s.feasible.1.2 _ rec
    have h₂ := real_inner_le_norm p (y-b)
    rw [norm_sub_rev y b] at h₂
    have h₃ : ‖p‖ * ‖b-y‖ ≤ α/2 := calc
      _ ≤ ‖p‖ * (α*r/2) := mul_le_mul_of_nonneg_left hb (norm_nonneg _)
      _ = α/2 * (r*‖p‖) := by ring
      _ ≤ α/2 * 1 := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_right old.1 (norm_nonneg _)).trans hp) (by positivity)
      _ = _ := mul_one _
    rw [inner_sub_right] at h₁ h₂ margin ⊢
    linarith

theorem commonBall (v : h.Valid C f D G) (s : h.Solution f x y t)
    (hr : 0 < r) (hG : 0 < G) (he : 4*r*G ≤ h.gap f D x t)
    (ha : 0 < α) (ha' : α ≤ 1) (X : ℕ → Set E) (δ : ℕ → ℝ)
    (init : ∀ a ∈ h.box, ∀ b : E, ‖b-a‖ ≤ D → b ∈ X 0) (hd : δ 0 = D)
    (n : ℕ) (steps : ∀ i < n, h.Step α (X i) (δ i) (X (i+1)) (δ (i+1))) :
    protectedBall y α r (X n) (δ n) := by
  induction n with
  | zero =>
    have h₀ := (certificate v s (v.fo _ v.init).1).2.2.2
    have hD : 4*r ≤ D := le_of_mul_le_mul_right (he.trans h₀) hG
    rw [hd]
    exact ⟨by linarith, fun b hb => init y s.feasible.1.1 b (by nlinarith)⟩
  | succ n ih =>
    exact preserve v s hr hG he ha ha' (steps n n.lt_succ_self)
      (ih fun i hi => steps i (Nat.lt_succ_of_lt hi))
end History
end Lemmata.LogarithmicLinearOracleComplexity
