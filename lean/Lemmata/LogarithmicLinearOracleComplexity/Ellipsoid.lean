module
public import Lemmata.LogarithmicLinearOracleComplexity.Recovery

/-! Section 2, Appendix A. Separate the ellipsoid geometry from recovery.
The two signs are tested at different points to lower-bound productive mass. -/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.Cuts
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {C Y : Set E} {f : E → ℝ} {D G : ℝ} {c : Cuts ι E}

theorem variation (v : c.Valid C Y f G) (hG : 0 ≤ G)
    (hCY : C ⊆ Y) (diam : ∀ a ∈ Y, ∀ b ∈ Y, ‖a-b‖ ≤ 2*D)
    (hg : ∀ i ∈ c.I, ‖c.g i‖ ≤ G) (hp : ∀ i ∈ c.I, ‖c.p i‖ ≤ G)
    {i : ι} (hi : i ∈ c.I) {y q : E} (hy : y ∈ Y) (hq : ‖q‖ ≤ G) :
    -(8*D*G) ≤ c.slack i y q := by
  have a : ‖c.g i - c.p i‖ ≤ 2*G :=
    (norm_sub_le _ _).trans (by linarith [hg i hi, hp i hi])
  have b : ‖c.p i - q‖ ≤ 2*G :=
    (norm_sub_le _ _).trans (by linarith [hp i hi])
  have lo (x y : E) (hx : ‖x‖ ≤ 2*G) (hy : ‖y‖ ≤ 2*D) :
      -(2*G*(2*D)) ≤ ⟪x,y⟫ :=
    (abs_le.mp ((abs_real_inner_le_norm x y).trans
      (mul_le_mul hx hy (norm_nonneg _) (by positivity)))).1
  rw [v.prod i hi, real_inner_comm (c.p i-q)]
  linarith [lo _ _ a (diam _ (v.point i hi) y hy),
    lo _ _ b (diam _ (v.point i hi) _ (hCY (v.atom i hi).1))]

def total (c : Cuts ι E) (w : ι → ℝ) (u : E × E) :=
  ∑ i ∈ c.T, w i * c.slack i u.1 u.2

def mass (c : Cuts ι E) (w : ι → ℝ) := ∑ i ∈ c.I, w i

/-- Geometric inputs from the two ellipsoid passes. H is the final affine
functional, normalized to width one. The last field asks for only half
the initial width predicted by the volume estimate, on the product. -/
structure Backward (c : Cuts ι E) (Y : Set E) (G L : ℝ) (Q : Set (E × E)) where
  plus : ι → ℝ
  minus : ι → ℝ
  H : E × E → ℝ
  pos : ∀ i ∈ c.T, 0 ≤ plus i
  neg : ∀ i ∈ c.T, 0 ≤ minus i
  incl : ∀ y ∈ Y, ∀ q : E, ‖q‖ ≤ G → (y,q) ∈ Q
  upper : ∀ u ∈ Q, H u + c.total plus u ≤ 1
  lower : ∀ u ∈ Q, -H u + c.total minus u ≤ 1
  width : ∃ u v : E × E, u.1 ∈ Y ∧ ‖u.2‖ ≤ G ∧ v.1 ∈ Y ∧ ‖v.2‖ ≤ G ∧
    L/2 ≤ H u - H v

namespace Backward
variable {Q : Set (E × E)} {L : ℝ} (b : c.Backward Y G L Q)

def coeff (i : ι) := b.plus i + b.minus i
def weights (i : ι) := b.coeff i / c.mass b.coeff

theorem massBound (v : c.Valid C Y f G)
    (hv : ∀ i ∈ c.I, ∀ y ∈ Y, ∀ q : E, ‖q‖ ≤ G → -(8*D*G) ≤ c.slack i y q) :
    L/2 - 2 ≤ 8*D*G * c.mass b.coeff := by
  have aux (w : ι → ℝ) (hw : ∀ i ∈ c.T, 0 ≤ w i) (u : E × E)
      (hy : u.1 ∈ Y) (hq : ‖u.2‖ ≤ G) :
      c.mass w * -(8*D*G) ≤ c.total w u := by
    unfold mass
    rw [Finset.sum_mul]
    exact (Finset.sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (hv i hi _ hy _ hq) (hw i (c.sub hi))).trans
      (c.dropSep v hw hy hq)
  obtain ⟨u,t,hu,hq,ht,hr,hw⟩ := b.width
  have he : c.mass b.coeff = c.mass b.plus + c.mass b.minus :=
    Finset.sum_add_distrib
  rw [he]
  linarith [aux _ b.pos u hu hq, aux _ b.neg t ht hr,
    b.upper u (b.incl _ hu _ hq), b.lower t (b.incl _ ht _ hr)]

omit [InnerProductSpace ℝ E] in
theorem residualBound (hm : 0 < c.mass b.coeff) {u : E × E} (hu : u ∈ Q) :
    c.total b.weights u ≤ 2 / c.mass b.coeff := by
  have eq : c.total b.weights u =
      (c.total b.plus u + c.total b.minus u) / c.mass b.coeff := by
    simp only [total, weights, coeff, div_mul_eq_mul_div, add_mul, Finset.sum_add_distrib,
      Finset.sum_div, add_div]
  rw [eq]
  exact div_le_div_of_nonneg_right (by linarith [b.upper u hu, b.lower u hu]) hm.le

/-- Full-budget branch of the enclosing-ball theorem, conditional on
the geometric properties of the ellipsoid passes above. R is the actual
maximum, so the bound is for the certificate as well as the primal error. -/
theorem enclosingBall {d : ℕ} {ε R : ℝ} (hd : 0 < d) (he : 0 < ε) (hlt : ε < D*G)
    (hL : L = Real.exp ((budget d D G ε : ℝ)/(4*(d : ℝ)*(2*d+1))))
    (hT : c.T.card ≤ budget d D G ε)
    (v : c.Valid C Y f G) (hG : 0 ≤ G)
    (hC : Convex ℝ C) (hCY : C ⊆ Y) (hf : ConvexOn ℝ Y f) (hl : Lip f Y G)
    (diam : ∀ a ∈ Y, ∀ t ∈ Y, ‖a-t‖ ≤ 2*D)
    (hg : ∀ i ∈ c.I, ‖c.g i‖ ≤ G) (hp : ∀ i ∈ c.I, ‖c.p i‖ ≤ G)
    (hr : IsGreatest (c.total b.weights '' Q) R) {x : E} (hx : x ∈ C) :
    c.I.card ≤ budget d D G ε ∧ (∀ i ∈ c.T, 0 ≤ b.weights i) ∧
    c.mass b.weights = 1 ∧ c.mix b.weights ∈ C ∧ f (c.mix b.weights) - f x ≤ R ∧ R ≤ ε := by
  obtain ⟨hlow, herr⟩ := budget_spec hd he hlt
  rw [Real.exp_neg, ← hL, ← div_eq_mul_inv] at herr
  rw [← hL] at hlow
  have hmass := b.massBound v (D := D) fun _ hi _ hy _ hq =>
    variation v hG hCY diam hg hp hi hy hq
  have hpos : 0 < 8*D*G := by linarith
  have hm : 0 < c.mass b.coeff := pos_of_mul_pos_right (by linarith : 0 < 8*D*G*c.mass b.coeff) hpos.le
  have hw : ∀ i ∈ c.T, 0 ≤ b.weights i :=
    fun i hi => div_nonneg (add_nonneg (b.pos i hi) (b.neg i hi)) hm.le
  have hone : c.mass b.weights = 1 := by
    unfold mass weights
    rw [← Finset.sum_div]
    exact div_self hm.ne'
  obtain ⟨hs, hgap⟩ := c.recovery v hG hC hCY hf hl hw hone (R := R)
    (fun y hy q hq => hr.2 ⟨(y,q), b.incl y hy q hq, rfl⟩) hx
  refine ⟨(Finset.card_le_card c.sub).trans hT, hw, hone, hs, hgap, ?_⟩
  obtain ⟨u,hu,rfl⟩ := hr.1
  refine (b.residualBound hm hu).trans (le_trans ?_ herr)
  rw [div_le_div_iff₀ hm (by linarith : 0 < L)]
  linarith
end Backward
end Lemmata.LogarithmicLinearOracleComplexity.Cuts
