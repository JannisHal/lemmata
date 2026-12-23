module
public import Lemmata.LogarithmicLinearOracleComplexity.Backward

@[expose] public section
noncomputable section
open scoped RealInnerProductSpace
open Set Real
namespace Lemmata.LogarithmicLinearOracleComplexity
variable {E K : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup K] [InnerProductSpace ℝ K]
  {C Y : Set E} {f : E → ℝ} {D G ε : ℝ}

theorem interiorBound (hl : Lip f Y G) (hG : 0 ≤ G)
    {x g : E} (hx : x ∈ interior Y) (hg : Supports f Y x g) : ‖g‖ ≤ G := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  let v := radial (r/2) g
  have hn : ‖v‖ ≤ r/2 := radial_norm (by positivity) g
  have hy : x + v ∈ Y := hb (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]; linarith)
  have h := (hg _ hy).trans (hl _ hy _ (interior_subset hx))
  rw [add_sub_cancel_left, real_inner_comm v g, radial_inner] at h
  nlinarith [mul_le_mul_of_nonneg_left hn hG]

theorem radialSeparation {x y o : E} (h : ‖y-o‖ ≤ ‖x-o‖) : 0 ≤ ⟪x-o,x-y⟫ := by
  have hle := (real_inner_le_norm (x-o) (y-o)).trans
    (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  rw [← real_inner_self_eq_norm_mul_norm] at hle
  rw [← sub_sub_sub_cancel_right x y o, inner_sub_right]
  exact sub_nonneg.mpr hle

namespace Cuts
variable {c : Cuts ℕ E} {Q : ℕ → Set (E × E)} {d : ℕ} {T : ℕ}

/-- Forward geometry in log-volume coordinates. The shortest-axis
condition compares the geometric mean of the semiaxes to the least
semiaxis. u and v attain the width on Q₀. Contracting about the center
by 1/2 maps Q₀ into the product. -/
structure Geometry (Q : ℕ → Set (E × E)) (T d : ℕ) (Y : Set E) (G : ℝ)
    (H : E × E → ℝ) where
  V : ℕ → ℝ
  compact : IsCompact (Q 0)
  incl : ∀ y ∈ Y, ∀ q : E, ‖q‖ ≤ G → (y,q) ∈ Q 0
  update : ∀ i < T, let n := 2*(d:ℝ)
                    V (i+1) - V i = log (n/(n+1)) + (n-1)/2 * log (n^2/(n^2-1))
  u : E × E
  v : E × E
  left : u ∈ Q 0
  right : v ∈ Q 0
  width : 0 < H u - H v
  shortest : V 0 - V T ≤ 2*(d:ℝ) * log (H u - H v)
  shrink : E × E → E × E
  inside : ∀ x ∈ Q 0, (shrink x).1 ∈ Y ∧ ‖(shrink x).2‖ ≤ G
  half : H (shrink u) - H (shrink v) = (H u - H v)/2

/-- End-to-end implication from a full run in unit-ball coordinates.
The weights are exactly the normalized sums of the two passes. -/
theorem extensionRun (hd : 0 < d) (he : 0 < ε) (hlt : ε < D*G)
    (hT : T = budget d D G ε)
    (a : c.Charts Q T K) {H : E × E → ℝ} (geo : Geometry Q T d Y G H)
    (plus : a.Pass H) (minus : a.Pass fun u => -H u)
    (v : c.Valid C Y f G) (hG : 0 ≤ G) (hC : Convex ℝ C)
    (hCY : C ⊆ Y) (hf : ConvexOn ℝ Y f) (hl : Lip f Y G)
    (diam : ∀ x ∈ Y, ∀ y ∈ Y, ‖x-y‖ ≤ 2*D)
    (hz : ∀ i ∈ c.I, c.z i ∈ interior Y) (hp : ∀ i ∈ c.I, ‖c.p i‖ ≤ G)
    (cont : ∀ i ∈ c.T, Continuous (fun u : E × E => c.slack i u.1 u.2))
    {x : E} (hx : x ∈ C) :
    let w := fun i => (plus.w i + minus.w i) / c.mass (fun j => plus.w j + minus.w j)
    ∃ R, IsGreatest (c.total w '' Q 0) R ∧ c.I.card ≤ budget d D G ε ∧
      (∀ i ∈ c.T, 0 ≤ w i) ∧ c.mass w = 1 ∧ c.mix w ∈ C ∧
      f (c.mix w) - f x ≤ R ∧ R ≤ ε := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hwidth := initialWidth (show 1 < 2*(d:ℝ) by linarith) geo.width geo.V
    geo.update geo.shortest
  rw [show 2*(2*(d:ℝ)) = 4*d by ring] at hwidth
  let b : c.Backward Y G (exp ((T:ℝ)/(4*d*(2*d+1)))) (Q 0) :=
    ⟨plus.w,minus.w,H,plus.nonneg,minus.nonneg,geo.incl,plus.bound,minus.bound,
      geo.shrink geo.u, geo.shrink geo.v, (geo.inside _ geo.left).1,
      (geo.inside _ geo.left).2, (geo.inside _ geo.right).1, (geo.inside _ geo.right).2,
      by rw [geo.half]; linarith⟩
  have hcont : Continuous (c.total b.weights) :=
    continuous_finsetSum _ (fun i hi => continuous_const.mul (cont i hi))
  obtain ⟨u,hu,hm⟩ := geo.compact.exists_isMaxOn ⟨_,geo.left⟩ hcont.continuousOn
  have hmax : IsGreatest (c.total b.weights '' Q 0) (c.total b.weights u) := by
    refine ⟨⟨u,hu,rfl⟩,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hm ht
  exact ⟨_,hmax,b.enclosingBall hd he hlt (by rw [hT])
    (by rw [a.indices, Finset.card_range, hT]) v hG hC hCY hf hl diam
    (fun i hi => interiorBound hl hG (hz i hi) (v.grad i hi)) hp hmax hx⟩
end Cuts
end Lemmata.LogarithmicLinearOracleComplexity
