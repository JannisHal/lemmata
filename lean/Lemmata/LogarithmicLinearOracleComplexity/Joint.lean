module
public import Lemmata.LogarithmicLinearOracleComplexity.Shortest
public import Mathlib.Analysis.InnerProductSpace.ProdL2
@[expose] public section
noncomputable section
open Real Module Set
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {D G : ℝ} {x : E} {d T : ℕ}

abbrev Joint (E : Type*) := WithLp 2 (E × E)
abbrev pack (u : E × E) : Joint E := WithLp.toLp 2 u

theorem dimension (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : finrank ℝ (Joint E) = 2*finrank ℝ E := by
  rw [(WithLp.linearEquiv 2 ℝ (E × E)).finrank_eq,finrank_prod,two_mul]

def diag (D G : ℝ) : Joint E →ₗ[ℝ] Joint E where
  toFun v := pack (D • v.ofLp.1,G • v.ofLp.2)
  map_add' v w := by simp [pack,smul_add,← WithLp.toLp_add,Prod.mk_add_mk]
  map_smul' t v := by simp [pack,smul_comm D t,smul_comm G t,← WithLp.toLp_smul]

theorem diagAdj (D G : ℝ) : LinearMap.adjoint (diag D G (E := E)) = diag D G := by
  apply LinearMap.ext
  intro v
  apply ext_inner_right ℝ
  intro w
  rw [LinearMap.adjoint_inner_left]
  simp [WithLp.prod_inner_apply,diag,pack,real_inner_smul_left,real_inner_smul_right]

def initial (x : E) (hd : 0 < D) (hg : 0 < G) : Box (Joint E) where
  center := pack (x,0)
  B := diag (√2*D) (√2*G)
  nz := by
    intro hz
    apply LinearMap.det_eq_zero_iff_ker_ne_bot.mp hz
    apply LinearMap.ker_eq_bot.mpr
    intro u v he
    have h₁ := congrArg (fun w : Joint E => w.ofLp.1) he
    have h₂ := congrArg (fun w : Joint E => w.ofLp.2) he
    apply (WithLp.linearEquiv 2 ℝ (E × E)).injective
    exact Prod.ext (smul_right_injective E (by positivity : √2*D ≠ 0) h₁)
      (smul_right_injective E (by positivity : √2*G ≠ 0) h₂)

variable (hd : 0 < D) (hg : 0 < G)

theorem initialShape (v : Joint E) :
    (initial x hd hg).shape v = diag (2*D^2) (2*G^2) v := by
  simp only [Box.shape,initial,diagAdj]
  change pack ((_ : ℝ) • ((_ : ℝ) • v.ofLp.1),(_ : ℝ) • ((_ : ℝ) • v.ofLp.2)) =
    pack ((2*D^2) • v.ofLp.1,(2*G^2) • v.ofLp.2)
  rw [smul_smul,smul_smul,← sq,← sq,mul_pow,mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

def raw (Q : Box (Joint E)) := WithLp.ofLp '' Q.carrier

theorem covers {y q : E} (hy : y ∈ Metric.closedBall x D) (hq : ‖q‖ ≤ G) :
    (y,q) ∈ raw (initial x hd hg) := by
  let v := pack ((√2*D)⁻¹ • (y-x),(√2*G)⁻¹ • q)
  refine ⟨_,⟨v,?_,rfl⟩,?_⟩
  · rw [Metric.mem_closedBall,dist_zero_right]
    apply le_of_sq_le_sq _ zero_le_one
    rw [WithLp.prod_norm_sq_eq_of_L2]
    have aux (a : E) {r : ℝ} (hr : 0 < r) (ha : ‖a‖ ≤ r) :
        ‖(√2*r)⁻¹ • a‖^2 ≤ 1/2 := by
      rw [norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,inv_pow,mul_pow,
        sq_sqrt (by norm_num : (0:ℝ) ≤ 2),inv_mul_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg a]
    rw [Metric.mem_closedBall,dist_eq_norm] at hy
    simp only [v,pack,WithLp.toLp_fst,WithLp.toLp_snd]
    linarith [aux _ hd hy,aux _ hg hq]
  · simp only [Box.chart,initial,diagAdj]
    change (x + (√2*D) • ((√2*D)⁻¹ • (y-x)),(0:E) + (√2*G) • ((√2*G)⁻¹ • q)) = _
    rw [smul_inv_smul₀ (by positivity),smul_inv_smul₀ (by positivity),add_sub_cancel,zero_add]

def shrink (x : E) (v : E × E) :=
  ((pack (x,0)) + (1/2:ℝ) • (pack v - pack (x,0))).ofLp

theorem inside {v : E × E} (hv : v ∈ raw (initial x hd hg)) :
    (shrink x v).1 ∈ Metric.closedBall x D ∧ ‖(shrink x v).2‖ ≤ G := by
  obtain ⟨_,⟨w,hw,rfl⟩,rfl⟩ := hv
  rw [Metric.mem_closedBall,dist_zero_right] at hw
  have hn := pow_le_pow_left₀ (norm_nonneg _) hw 2
  rw [WithLp.prod_norm_sq_eq_of_L2] at hn
  have a : ‖w.ofLp.1‖ ≤ 1 := by change ‖w.fst‖ ≤ 1; nlinarith [sq_nonneg ‖w.snd‖]
  have b : ‖w.ofLp.2‖ ≤ 1 := by change ‖w.snd‖ ≤ 1; nlinarith [sq_nonneg ‖w.fst‖]
  have aux (y : E) (h : ‖y‖ ≤ 1) {r : ℝ} (hr : 0 < r) : ‖(1/2:ℝ) • ((√2*r) • y)‖ ≤ r := by
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),
      Real.norm_of_nonneg (by positivity)]
    have hs : √2 ≤ 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    nlinarith [mul_le_mul_of_nonneg_left h (show 0 ≤ √2*r by positivity)]
  simp only [shrink,Box.chart,initial,diagAdj,pack,WithLp.toLp_ofLp,add_sub_cancel_left]
  simpa [diag,pack,Metric.mem_closedBall,dist_eq_norm]
    using And.intro (aux _ a hd) (aux _ b hg)
end Lemmata.LogarithmicLinearOracleComplexity.Ell
