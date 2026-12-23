module
public import Lemmata.LogarithmicLinearOracleComplexity.Joint
@[expose] public section
noncomputable section
open Real Module Set
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.Ell
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {D G : ℝ} {x : E} {d T : ℕ}


structure Flight (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (T : ℕ) where
  Q : ℕ → Box (Joint E)
  e : ℕ → Joint E
  g : ℕ → E
  s : ℕ → E
  I : Finset ℕ
  sub : I ⊆ Finset.range T
  dim : 1 < (finrank ℝ (Joint E) : ℝ)
  nz : ∀ i < T, e i ≠ 0
  next : ∀ i, ∀ h : i < T, Q (i+1) = (Q i).next dim (nz i h)

namespace Flight
variable (a : Flight E T)
def cuts : Cuts ℕ E :=
  ⟨Finset.range T,a.I,a.sub,fun i => (a.Q i).center.ofLp.1,
    fun i => (a.Q i).center.ofLp.2,a.s,a.g,
    fun i y q => ⟪a.e i,(a.Q i).center-pack (y,q)⟫⟩

def charts : a.cuts.Charts (fun i => raw (a.Q i)) T (Joint E) where
  chart i v := ((a.Q i).chart v).ofLp
  e i := (a.Q i).B (a.e i)
  indices := rfl
  nonzero i hi := (a.Q i).nonzero (a.nz i hi)
  onto := by
    rintro i _ _ ⟨_,⟨v,hv,rfl⟩,rfl⟩
    exact ⟨v,by rwa [Metric.mem_closedBall,dist_zero_right] at hv,rfl⟩
  slack := by
    intro i hi v
    change ⟪a.e i,(a.Q i).center - pack ((a.Q i).chart v).ofLp⟫ = _
    rw [pack,WithLp.toLp_ofLp,Box.chart,sub_add_cancel_left,inner_neg_right,
      LinearMap.adjoint_inner_right]
  half := by
    intro i hi v hv h
    refine ⟨(a.Q i).chart v,?_,rfl⟩
    rw [a.next i hi]
    exact (a.Q i).retains a.dim (a.nz i hi) hv h

def H (h : Joint E) (x : E × E) := ⟪h,pack x - (a.Q T).center⟫

theorem extremes {h : Joint E} (s : (a.Q 0).Shortest (a.Q T) h) :
    ∃ u ∈ raw (a.Q 0), ∃ v ∈ raw (a.Q 0),
      a.H h u - a.H h v = 2*‖(a.Q 0).B h‖ := by
  let Q := a.Q 0
  let w := Q.normal h
  have hw : ‖w‖ = 1 := Q.norm_normal s.ne
  refine ⟨_,⟨_,⟨w,by simp [Metric.mem_closedBall,hw],rfl⟩,rfl⟩,
    _,⟨_,⟨-w,by simp [Metric.mem_closedBall,hw],rfl⟩,rfl⟩,?_⟩
  have eq : ⟪Q.B h,w⟫ = ‖Q.B h‖ := by
    rw [real_inner_comm]; simpa [w,Box.normal] using radial_inner 1 (Q.B h)
  simp only [H,pack,WithLp.toLp_ofLp,Box.chart,inner_sub_right,inner_add_right,
    LinearMap.adjoint_inner_right,inner_neg_right]
  unfold Q at eq
  linarith

theorem geometry (hd : 0 < D) (hg : 0 < G) (start : a.Q 0 = initial x hd hg)
    {h : Joint E} (s : (a.Q 0).Shortest (a.Q T) h) :
    Nonempty (Cuts.Geometry (fun i => raw (a.Q i)) T (finrank ℝ E)
      (Metric.closedBall x D) G (a.H h)) := by
  obtain ⟨u,hu,v,hv,eq⟩ := a.extremes s
  have dim : (finrank ℝ (Joint E) : ℝ) = 2*(finrank ℝ E : ℝ) := by
    rw [dimension]; push_cast; rfl
  refine ⟨⟨fun i => (a.Q i).V,(a.Q 0).compact.image (WithLp.prod_continuous_ofLp _ _ _),
    ?_,?_,u,v,hu,hv,eq.symm ▸ s.width,?_,shrink x,?_,?_⟩⟩
  · intro y hy q hq; rw [start]; exact covers hd hg hy hq
  · intro i hi
    have hu := (a.Q i).logUpdate a.dim (a.nz i hi) rfl
    rw [a.next i hi]
    simpa only [dim] using hu
  · rw [eq,← dim]; exact s.mean
  · intro y hy
    rw [start] at hy
    exact inside hd hg hy
  · simp only [H,shrink,pack,WithLp.toLp_ofLp,inner_sub_right,inner_add_right,
      real_inner_smul_right]
    ring

/-- Slopes in original coordinates, indexed before processing cut i. -/
def slope (h : Joint E) (i : ℕ) : Joint E :=
  if _hi : i < T then
    let l := slope h (i+1)
    l - multiplier ((a.Q i).B (a.e i)) ((a.Q i).B l) • a.e i
  else h
termination_by T-i

def weight (h : Joint E) (i : ℕ) :=
  multiplier ((a.Q i).B (a.e i)) ((a.Q i).B (a.slope h (i+1)))

theorem formula (h : Joint E) (i : ℕ) :
    a.weight h i = max 0 (⟪a.e i,(a.Q i).shape (a.slope h (i+1))⟫ /
      ⟪a.e i,(a.Q i).shape (a.e i)⟫) := by
  simp only [weight,multiplier,Box.shape,LinearMap.adjoint_inner_right]

theorem difference (h : Joint E) (i : ℕ) (hi : i ≤ T) (x y : E × E) :
    Cuts.Charts.current a.cuts (a.H h) (a.weight h) i x -
    Cuts.Charts.current a.cuts (a.H h) (a.weight h) i y =
    ⟪a.slope h i,pack x - pack y⟫ := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [slope,dite_eq_right (lt_irrefl _)]
    simp [Cuts.Charts.current,Cuts.total,cuts,H,inner_sub_right]
  | of_succ i hi ih =>
    have step : a.slope h i = a.slope h (i+1) - a.weight h i • a.e i := by
      rw [slope,dite_eq_left hi]; rfl
    rw [step,inner_sub_left,real_inner_smul_left,← ih]
    simp only [Cuts.Charts.current,Finset.sum_range_succ,cuts,inner_sub_right]
    ring

def pass (h : Joint E) (hs : 2*‖(a.Q T).B h‖ = 1) : a.charts.Pass (a.H h) where
  w := a.weight h
  slope i := (a.Q i).B (a.slope h (i+1))
  intercept i := Cuts.Charts.current a.cuts (a.H h) (a.weight h) (i+1) (a.Q i).center.ofLp
  update _ _ := rfl
  affine := by
    intro i hi v
    have d := a.difference h (i+1) hi ((a.Q i).chart v).ofLp (a.Q i).center.ofLp
    simp only [pack,WithLp.toLp_ofLp,Box.chart,add_sub_cancel_left,
      LinearMap.adjoint_inner_right] at d
    exact (sub_eq_iff_eq_add'.mp d)
  terminal := by
    rintro _ ⟨_,hu,rfl⟩
    have hle : ⟪h,_ - (a.Q T).center⟫ ≤ √⟪h,(a.Q T).shape h⟫ :=
      ((a.Q T).support h).2 (mem_image_of_mem _ hu)
    rw [Box.quadratic,sqrt_sq (norm_nonneg _)] at hle
    exact hle.trans (by linarith)

def negativePass (h : Joint E) (hs : 2*‖(a.Q T).B h‖ = 1) :
    a.charts.Pass (fun x => -a.H h x) := by
  have e : (fun x => -a.H h x) = a.H (-h) := by ext; simp [H]
  let m := a.pass (-h) (by simpa using hs)
  refine ⟨m.w,m.slope,m.intercept,m.update,?_,?_⟩
  · rw [e]; exact m.affine
  · intro u hu
    simpa [H] using m.terminal u hu

def residual (w : ℕ → ℝ) :=
  let e := ∑ i ∈ Finset.range T, w i • a.e i
  a.cuts.total w (a.Q 0).center.ofLp + √⟪e,(a.Q 0).shape e⟫

theorem residualMax (w : ℕ → ℝ) :
    IsGreatest (a.cuts.total w '' raw (a.Q 0)) (a.residual w) := by
  let e := ∑ i ∈ Finset.range T, w i • a.e i
  let Q := a.Q 0
  have eq (y : Joint E) : a.cuts.total w y.ofLp =
      a.cuts.total w Q.center.ofLp + ⟪e,Q.center-y⟫ := by
    simp only [Cuts.total,cuts,pack,e,sum_inner,real_inner_smul_left,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intros
    simp only [inner_sub_right]
    ring
  have H := Q.support (-e)
  rw [Q.quadratic,map_neg,norm_neg,← Q.quadratic e] at H
  constructor
  · obtain ⟨u,hu,he⟩ := H.1
    refine ⟨_,⟨u,hu,rfl⟩,?_⟩
    rw [eq,← neg_sub u Q.center,inner_neg_right]
    simp only [inner_neg_left] at he
    exact congrArg (_ + ·) he
  · rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    have hle : ⟪-e,u-Q.center⟫ ≤ √⟪e,Q.shape e⟫ := H.2 ⟨u,hu,rfl⟩
    rw [eq,← neg_sub u Q.center,inner_neg_right,← inner_neg_left]
    exact add_le_add_right hle _
end Flight
end Lemmata.LogarithmicLinearOracleComplexity.Ell
