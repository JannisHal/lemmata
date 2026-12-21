module

public import Lemmata.ConstantCurvature.Sphere.Cap
public import Lemmata.ConstantCurvature.Sphere.Bounds

@[expose] public section

/-!
# The comparison inequalities for caps

For three points of a cap and a bound `D < π` on the distance from `p` along the geodesic from
`x` to `y`: both cosine inequalities with the constants `D cot D` and `1`, and the Hessian
bound. Hence a cap satisfies the three comparison inequalities of the core for the curvature
bounds `1` and `1`.
-/

namespace Lemmata.ConstantCurvature.Sphere.Cap

open Real Lemmata.Riemannian
open scoped RealInnerProductSpace

noncomputable section Comparison

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {c : Sphere V} {r : ℝ} {hr : r < π/2}

/-- The two quadratic comparisons and the transported-log bound for the
same triangle. Only the distances to the segment, not the whole cap, enter `D`. -/
theorem comparison (x y p : Cap c r hr) {D : ℝ}
    (hb : ∀ t ∈ Set.Icc (0:ℝ) 1, dist p (geodesic x y t) ≤ D) (hu : D < π) :
    (xcot D*dist x y^2+dist x p^2-dist y p^2 ≤ 2*⟪logMap x y,logMap x p⟫ ∧
      2*⟪logMap x y,logMap x p⟫ ≤ dist x y^2+dist x p^2-dist y p^2) ∧
    ‖transport y x (logMap y p) - logMap x p + ((1+xcot D)/2) • logMap x y‖ ≤
      (1-xcot D)/2 * dist x y := by
  rcases dist_nonneg (x := x) (y := y) |>.eq_or_lt with h|h
  · rw [dist_eq_zero.mp h.symm,logMap_self,inner_zero_left,transport_self];simp
  obtain ⟨C,hy,hl,hg⟩ := exists_circle (show 0 < dist x.point y.point from h) (short x y)
  have hd (t : ℝ) (ht : t ∈ Set.Icc 0 (dist x y)) : C.rad p.point t ≤ D := by
    have H : t / dist x y ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg ht.1 h.le,(div_le_one h).mpr ht.2⟩
    have he := hb _ H
    rw [dist_comm,dist_eq,geodesic_point x y H] at he
    change dist (expPt x.point ((t/dist x y) • logVec x.point y.point)) p.point ≤ D at he
    rw [hg _ H.1,← dist_eq x y,div_mul_cancel₀ _ h.ne'] at he
    exact he
  have hz : C.rad p.point 0 = dist x p := by rw [Circle.rad,C.pt_zero];rfl
  have hy' : C.rad p.point (dist x y) = dist y p := by rw [Circle.rad,dist_eq x y,hy];rfl
  have hi : ⟪logMap x y,logMap x p⟫ = dist x y*C.j p.point 0 := by
    change ⟪(logVec x.point y.point : V),(logVec x.point p.point : V)⟫ = _
    rw [hl,C.frame_zero,real_inner_smul_left,C.field_proj];rfl
  constructor
  · have H := C.quadratic p.point h.le hd hu
    rw [hz,hy'] at H
    rw [hi,← mul_assoc]
    exact H
  · have he := C.frame p.point (show 0 ≤ dist x.point y.point from h.le) (short x y)
    rw [hy] at he
    change ‖move y.point x.point (logVec y.point p.point : V) - (logVec x.point p.point : V) +
      ((1+xcot D)/2) • (logVec x.point y.point : V)‖ ≤ _
    rw [he,C.frame_zero,hl,smul_smul]
    exact C.transported p.point hd hu ⟨h.le,le_rfl⟩

theorem diameter (x y : Cap c r hr) : dist x y ≤ 2*r := by
  rw [dist_eq]
  linarith only [x.mem,y.mem,dist_triangle x.point c y.point,dist_comm c y.point]

/-- The upper comparison needs no supplied radius: the cap gives one. -/
theorem upper (c : Sphere V) {r : ℝ} (hr : r < π/2) : CosineUpper (Cap c r hr) 1 := by
  intro x y p
  rw [zeta_eq,ite_eq_right (by norm_num : ¬(1:ℝ)<0),one_mul]
  exact (comparison x y p (D := 2*r) (fun _ _ => diameter _ _) (by linarith only [hr])).1.2

theorem lower (c : Sphere V) {r : ℝ} (hr : r < π/2) : CosineLower (Cap c r hr) 1 := by
  intro x y p D hb hu
  have h : D < π := by simpa using hu zero_lt_one
  rw [delta_eq,ite_eq_left zero_lt_one,sqrt_one,mul_one]
  exact (comparison x y p hb h).1.1

theorem hessian (c : Sphere V) {r : ℝ} (hr : r < π/2) : HessianBound (Cap c r hr) 1 1 := by
  intro x y p D hb hu
  have h : D < π := by simpa using hu zero_lt_one
  rw [delta_eq,ite_eq_left zero_lt_one,sqrt_one,mul_one,zeta_eq,ite_eq_right (by norm_num : ¬(1:ℝ)<0)]
  exact (comparison x y p hb h).2

/-- Closed caps strictly smaller than a hemisphere satisfy the three core
comparison inequalities for curvature `+1`, over arbitrary real inner product spaces. -/
theorem curvature (c : Sphere V) {r : ℝ} (hr : r < π/2) : CurvatureBounds (Cap c r hr) 1 1 :=
  ⟨upper c hr,lower c hr,hessian c hr⟩

end Comparison
end Lemmata.ConstantCurvature.Sphere.Cap
