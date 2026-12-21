module

public import Lemmata.ConstantCurvature.Sphere.Transport

@[expose] public section

/-!
# Caps as geodesic spaces

A closed cap of radius `r < π / 2` contains no antipodal pair and contains the shorter arcs
between its points. With the angular distance, the tangent hyperplanes, the logarithm of the
sphere, the points of the shorter arcs and the parallel transport, it is a geodesic space in
the sense of the core. Its logarithms at `x` are exactly the tangent vectors `w` with
`‖w‖ < π` whose exponential lies in the cap, so no nontrivial cap has an exponential map in
the sense of the core. The spherical law of cosines holds in every cap.
-/

namespace Lemmata.ConstantCurvature.Sphere

open Real Lemmata.Riemannian
open scoped RealInnerProductSpace

noncomputable section Caps

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A point of the closed cap of radius `r < π / 2` around `c`. -/
@[ext] structure Cap (c : Sphere V) (r : ℝ) (_hr : r < π/2) where
  point : Sphere V
  mem : dist point c ≤ r

namespace Cap

variable {c : Sphere V} {r : ℝ} {hr : r < π/2}

/-- The angular distance on a cap. -/
noncomputable instance metricSpace : MetricSpace (Cap c r hr) :=
  MetricSpace.induced point (fun _ _ h => Cap.ext h) inferInstance

theorem dist_eq (x y : Cap c r hr) : dist x y = dist x.point y.point := rfl

theorem short (x y : Cap c r hr) : dist x.point y.point < π :=
  dist_lt_pi_in_cap c _ _ hr x.mem y.mem

/-- **The points of the geodesics** of a cap: for `t ∈ [0, 1]`, the point
`exp_x (t log_x y)` of the shorter arc from `x` to `y`, which lies in the cap; for other `t`
the point `x`. -/
def arc (x y : Cap c r hr) (t : ℝ) : Cap c r hr :=
  if ht : t ∈ Set.Icc (0:ℝ) 1 then
    ⟨expPt x.point (t • logVec x.point y.point),
      cap_of_dist_add c _ _ _ hr x.mem y.mem (segment (short x y) ht).2.2.2⟩
  else x

theorem arc_point (x y : Cap c r hr) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (arc x y t).point = expPt x.point (t • logVec x.point y.point) := by rw [arc,dite_eq_left ht]

/-- The eight laws of a geodesic space for a closed cap of radius less than `π / 2`. -/
theorem laws (c : Sphere V) {r : ℝ} (hr : r < π/2) :
    GeodesicLaws (M := Cap c r hr) (T := fun x => tangent x.point)
      (fun x y => logVec x.point y.point) arc (fun x y => parallel (short x y)) := by
  refine ⟨fun x y => norm_logVec (short x y),?_,?_,?_,?_,fun x y => parallel_log (short x y),
    fun x y => parallel_back (short x y) (short y x),fun x => parallel_self (short x x)⟩
  · intro x y z h
    apply Cap.ext
    dsimp only at h
    rw [← expPt_logVec (short x y),← expPt_logVec (short x z),h]
  · intro x y t ht
    dsimp only
    rw [arc_point x y ht]; exact (segment (short x y) ht).1
  · intro x y t ht
    dsimp only
    rw [arc_point x y ht]; exact (segment (short x y) ht).2.1
  · intro x y t ht
    change t • logVec (arc x y t).point y.point + (1-t) • logVec (arc x y t).point x.point = 0
    rw [arc_point x y ht]; exact (segment (short x y) ht).2.2.1

/-- **A cap is a geodesic space**: with the tangent hyperplanes, the logarithm of the sphere,
the points of the shorter arcs and the parallel transport. -/
noncomputable instance geodesicSpace : GeodesicSpace (Cap c r hr) (fun x => tangent x.point) where
  logMap x y := logVec x.point y.point
  geodesic := arc
  transport x y := parallel (short x y)
  laws := laws c hr

theorem geodesic_point (x y : Cap c r hr) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (geodesic x y t).point = expPt x.point (t • logMap x y) := arc_point x y ht

/-- **The logarithms of a cap.** A tangent vector `w` at `x` is the logarithm of a point of the
cap if and only if `‖w‖ < π` and the exponential of `w` lies in the cap. -/
theorem range_log (x : Cap c r hr) (w : tangent x.point) :
    (∃ y : Cap c r hr, logMap x y = w) ↔ ‖w‖ < π ∧ dist (expPt x.point w) c ≤ r := by
  constructor
  · rintro ⟨y,rfl⟩
    change ‖logVec x.point y.point‖ < π ∧ dist (expPt x.point (logVec x.point y.point)) c ≤ r
    rw [norm_logVec (short x y),expPt_logVec (short x y)]
    exact ⟨short x y,y.mem⟩
  · rintro ⟨hw,hm⟩
    exact ⟨⟨expPt x.point w,hm⟩,logVec_expPt _ _ hw⟩

/-- **No exponential map.** If the tangent space at some point is not zero, the cap has no
exponential map in the sense of the core: a tangent vector of norm `π` is not a logarithm. -/
theorem no_total_exp (x : Cap c r hr) {w : tangent x.point} (hw : w ≠ 0) :
    ¬Nonempty (HasExpMap (Cap c r hr) (fun z => tangent z.point)) := by
  rintro ⟨e⟩
  let v := (π/‖w‖) • w
  have hn : ‖v‖ = π := by
    have hp := norm_pos_iff.mpr hw
    unfold v; rw [norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hp.ne']
  exact hn.not_lt ((range_log x v).mp ⟨e.expMap x v,e.logMap_expMap x v⟩).1

/-- **The spherical law of cosines**, also for coincident points. -/
theorem cosine_law (x y p : Cap c r hr) :
    cos (dist y p) = cos (dist x y)*cos (dist x p) +
      sinc (dist x y)*sinc (dist x p)*⟪logMap x y,logMap x p⟫ := by
  have e (z : Cap c r hr) : z.point.vec = cos (dist x z) • x.point.vec +
      sinc (dist x z) • (logVec x.point z.point : V) := by
    have h := congrArg Sphere.vec (expPt_logVec (short x z))
    simp only [expPt,norm_logVec (short x z)] at h
    exact h.symm
  change cos (dist y.point p.point) = cos (dist x y)*cos (dist x p) +
    sinc (dist x y)*sinc (dist x p)*⟪(logVec x.point y.point : V),(logVec x.point p.point : V)⟫
  rw [cos_dist,e y,e p]
  simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_comm x.point.vec (logVec x.point y.point : V),normal,self]
  ring

end Cap
end Caps
end Lemmata.ConstantCurvature.Sphere
