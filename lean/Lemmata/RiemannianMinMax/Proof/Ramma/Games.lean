module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Blocks
public import Lemmata.RiemannianMinMax.Proof.Sion
public import Lemmata.RiemannianMinMax.Proof.Regularization

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian Lemmata.RiemannianAcceleration
open scoped RealInnerProductSpace

noncomputable section Games

/-- The two partial-gradient oracles are oriented for minimization: `gy` is for
`-f`. The payoff itself is used only in specifications. -/
structure Game {M N : Type*} (T : M → Type*) (S : N → Type*) where
  f : M → N → ℝ
  gx : ∀ x, N → T x
  gy : ∀ y, M → S y
  a : Scale
  b : Scale
  cross : ℝ

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {D ξ : ℝ}
  {A : Domain M D ξ} {B : Domain N D ξ} {F : Game T S}

/-- Slice moduli, ambient bounds and cross partial estimates are uniform.
Strong convexity is only needed for a slice when it is actually solved. -/
structure Regular (A : Domain M D ξ) (B : Domain N D ξ) (F : Game T S) : Prop where
  x : ∀ y ∈ B.X, Slice A F.a (fun u => F.f u y) (fun u => F.gx u y)
  y : ∀ x ∈ A.X, Slice B F.b (fun v => -F.f x v) (fun v => F.gy v x)
  xy : ∀ x ∈ A.X, ∀ y ∈ B.X, ∀ z ∈ B.X, ‖F.gx x y - F.gx x z‖ ≤ F.cross*dist y z
  yx : ∀ y ∈ B.X, ∀ x ∈ A.X, ∀ z ∈ A.X, ‖F.gy y x - F.gy y z‖ ≤ F.cross*dist x z
  nonneg : 0 ≤ F.cross

def Game.swap (F : Game T S) : Game S T :=
  ⟨fun y x => -F.f x y, F.gy, F.gx, F.b, F.a, F.cross⟩

theorem Regular.swap (h : Regular A B F) : Regular B A F.swap := by
  refine ⟨h.y,fun y hy => ?_,h.yx,h.xy,h.nonneg⟩
  simpa only [Game.swap,neg_neg] using h.x y hy

/-- A common smoothness and norm bound for all possible primal centers. -/
def shifted (A : Domain M D ξ) (a : Scale) {γ : ℝ} (hγ : 0 < γ) : Scale :=
  ⟨a.μ + γ⁻¹,a.L + zeta A.κ (2*D)/γ,a.G + 2*D/γ,
    add_pos a.smooth (div_pos (zeta_pos _ (mul_nonneg (by norm_num) A.nonneg)) hγ),
    add_pos_of_pos_of_nonneg a.bound (div_nonneg (mul_nonneg (by norm_num) A.nonneg) hγ.le)⟩

def Game.prox (F : Game T S) (A : Domain M D ξ) {γ : ℝ} (hγ : 0 < γ) (c : M) : Game T S :=
  ⟨primalProxPayoff F.f γ c, fun x y => F.gx x y - γ⁻¹ • logMap x c, F.gy,
    shifted A F.a hγ, F.b, F.cross⟩

/-- A possibly exterior proximal center changes neither cross constant. The same
transfer, after swapping the players, supplies the twice-regularized game. -/
theorem Regular.prox (h : Regular A B F) {γ : ℝ} (hγ : 0 < γ) {c : M} (hc : A.Near c) :
    Regular A B (F.prox A hγ c) := by
  refine ⟨fun y hy => ?_, fun x hx => ?_, ?_, h.yx, h.nonneg⟩
  · have H := h.x y hy
    have hh := regularization_min_slice (f := F.f) (y := y) (b := y) (νy := 0) A.geom.1
      A.geom.2.1 le_rfl (inv_nonneg.mpr hγ.le) hc H.strong H.smooth
    have he : (fun x => regularizedPayoff F.f γ⁻¹ 0 c y x y) =
        fun x => primalProxPayoff F.f γ c x y := by
      funext x; unfold regularizedPayoff primalProxPayoff; ring
    rw [he,show γ⁻¹ * zeta A.κ (2*D) = zeta A.κ (2*D) / γ by ring] at hh
    refine ⟨H.cont.add (show ContinuousOn (fun x => dist x c ^ 2 / (2 * γ)) A.X by fun_prop),
      hh.1,hh.2,fun x hx => ?_⟩
    have ht := norm_sub_le (F.gx x y) (γ⁻¹ • logMap x c)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hγ.le),norm_logMap] at ht
    have hh' := add_le_add (H.bound x hx) (mul_le_mul_of_nonneg_left (hc x hx) (inv_nonneg.mpr hγ.le))
    rw [← div_eq_inv_mul (2*D)] at hh'
    exact ht.trans hh'
  · have H := h.y x hx
    refine ⟨?_,fun u hu v hv => ?_,fun u hu v hv => ?_,H.bound⟩
    · simpa only [Game.prox,primalProxPayoff,neg_add] using!
        H.cont.add (continuousOn_const (c := -(dist x c ^ 2 / (2 * γ))))
    · dsimp only [Game.prox,primalProxPayoff]; linarith only [H.strong u hu v hv]
    · dsimp only [Game.prox,primalProxPayoff]; linarith only [H.smooth u hu v hv]
  · intro x hx y hy z hz
    simp only [Game.prox,regularization_cross_difference]
    exact h.xy x hx y hy z hz

theorem Slice.lip {a : Scale} {f : M → ℝ} {g : ∀ x, T x} (h : Slice A a f g)
    (hμ : 0 ≤ a.μ) {x z : M} (hx : x ∈ A.X) (hz : z ∈ A.X) : f x - f z ≤ a.G * dist x z := by
  have h₁ := h.strong.gConvexOn hμ x hx z hz
  have h₂ := real_inner_le_norm (-g x) (logMap x z)
  rw [inner_neg_left,norm_neg,norm_logMap] at h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right (h.bound x hx) (dist_nonneg (x := x) (y := z))]

namespace Regular

variable (h : Regular A B F)
include h

theorem maxResp {x : M} (hx : x ∈ A.X) (hy : B.X.Nonempty) : ∃ y, IsMaxResponse B.X F.f x y := by
  obtain ⟨y,hb,hm⟩ := B.comp.exists_isMinOn hy (h.y _ hx).cont
  exact ⟨y,hb,fun _ ha => neg_le_neg_iff.mp (hm ha)⟩

theorem continuous {x : M} (hx : x ∈ A.X) : ContinuousOn (F.f x) B.X := by
  have hh : ContinuousOn (fun v => - -F.f x v) B.X := (h.y x hx).cont.neg
  simpa only [neg_neg] using hh

theorem upper : ∀ x ∈ A.X, BddAbove (F.f x '' B.X) :=
  fun _ hx => B.comp.bddAbove_image (h.continuous hx)

theorem saddle (ha : 0 < F.a.μ) (hb : 0 < F.b.μ) {x : M} {y : N} (hx : x ∈ A.X) (hy : y ∈ B.X) :
    ∃ p q, IsSaddlePointOn A.X B.X F.f p q := by
  apply Proof.geodesic_sion_convex_concave_aux A.cvx B.cvx _ _ _ hx hy (.inl A.comp) (.inl B.comp)
  · exact ⟨fun _ hv => ((h.x _ hv).strong.gConvexOn ha.le).geodesicallyConvexOn A.cvx,
      fun _ hu => ((h.y _ hu).strong.gConvexOn hb.le).geodesicallyConvexOn B.cvx⟩
  · exact fun _ hv => (h.x _ hv).cont.lowerSemicontinuousOn
  · exact fun _ hu => (h.continuous hu).upperSemicontinuousOn

theorem sensitive {p x : M} {q b : N} (hs : IsSaddlePointOn A.X B.X F.f p q)
    (hμ : 0 < F.b.μ) (hx : x ∈ A.X) (hb : IsMaxResponse B.X F.f x b) :
    dist b q ≤ F.cross/F.b.μ * dist x p :=
  Proof.min_response_dist B.X F.swap.f F.gy F.b.μ F.cross F.b.L F.b.L x p b q B.cvx hμ
    (h.y _ hx).strong (h.y _ hx).smooth (h.y _ hs.1).smooth (h.yx q hs.2.1 x hx p hs.1)
    ⟨hb.1, fun _ hv => neg_le_neg (hb.2 _ hv)⟩ ⟨hs.2.1, fun _ hv => neg_le_neg (hs.2.2.2 _ hv)⟩

theorem weak {p : M} {q : N} (hs : IsSaddlePointOn A.X B.X F.f p q)
    (ha : 0 < F.a.μ) (hb : 0 < F.b.μ) (hw : 4*F.cross^2 ≤ F.a.μ*F.b.μ) :
    RABRSensitivity A.X B.X F.f (Real.sqrt (F.b.μ/F.a.μ)) p q := by
  apply rabr_sensitivity (gx := F.gx) (gy := fun x y => -F.gy y x) (Lx := F.a.L) (Ly := F.b.L)
    A.cvx B.cvx ha hb h.nonneg hw hs (fun y hy => (h.x y hy).strong) _
      (fun y hy => (h.x y hy).smooth) _ h.xy
  · intro y hy x hx z hz
    rw [neg_sub_neg,norm_sub_rev]; exact h.yx y hy x hx z hz
  · intro x hx; simpa only [neg_neg] using (h.y x hx).strong
  · intro x hx; simpa only [neg_neg] using (h.y x hx).smooth

end Regular
end Games
end Lemmata.RiemannianMinMax.Ramma
