module
public import Lemmata.LogarithmicLinearOracleComplexity.Bodies
@[expose] public section
noncomputable section
open Set MeasureTheory Module Real
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.PDL
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : Parameters}

structure Data (μ : Measure E) (p : Parameters) where
  dim : finrank ℝ E = p.d
  C : Set E
  f : E → ℝ
  x : E
  D : ℝ
  G : ℝ
  hd : 0 < D
  hg : 0 < G
  compact : IsCompact C
  convex : Convex ℝ C
  start : x ∈ C
  diam : ∀ a ∈ C, ‖x-a‖ ≤ D
  oracle : ∀ a ∈ C, ∃ g, Supports f C a g ∧ ‖g‖ ≤ G
  centers : Centers μ p

variable {b : Data μ p}

structure Log (b : Data μ p) where
  h : History E
  valid : h.Valid b.C b.f b.D b.G
  orig : h.x₀ = b.x
  box : h.box = cube b.x b.D
  fe : h.eval.Finite
  fl : h.lmo.Finite

namespace Log
def archive (l : Log b) := insert l.h.x₀ (Prod.snd '' l.h.lmo)

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem subset (l : Log b) : l.archive ⊆ b.C := by
  rintro a (rfl|⟨v,hv,rfl⟩)
  · rw [l.orig]; exact b.start
  · exact (l.valid.lmo v hv).1

def addFO (l : Log b) (x g : E) (hx : x ∈ convexHull ℝ l.archive)
    (hg : Supports b.f b.C x g ∧ ‖g‖ ≤ b.G) : Log b where
  h := { l.h with eval := insert (x,g) l.h.eval }
  valid := by
    refine ⟨l.valid.box_mem, .inr l.valid.init, l.valid.diam, ?_, l.valid.lmo, ?_⟩
    · rintro a (rfl|ha)
      · exact ⟨convexHull_min l.subset b.convex hx,hg⟩
      · exact l.valid.fo _ ha
    · rintro a (rfl|ha)
      · exact hx
      · exact l.valid.mixture _ ha
  orig := l.orig
  box := l.box
  fe := l.fe.insert _
  fl := l.fl

def addLM (l : Log b) (u a : E) (ha : Atom b.C u a) : Log b where
  h := { l.h with lmo := insert (u,a) l.h.lmo }
  valid := by
    refine ⟨l.valid.box_mem, l.valid.init, l.valid.diam, l.valid.fo, ?_, ?_⟩
    · rintro v (rfl|hv)
      · exact ha
      · exact l.valid.lmo _ hv
    · intro v hv
      exact convexHull_mono (insert_subset_insert (image_mono (subset_insert _ _)))
        (l.valid.mixture _ hv)
  orig := l.orig
  box := l.box
  fe := l.fe
  fl := l.fl.insert _

omit [BorelSpace E] in
theorem solve (l : Log b) : ∃ x y t, l.h.Solution b.f x y t :=
  History.existsSolution l.valid (l.box.symm ▸ (cubeSolid (μ := μ) b.x b.hd).compact) l.fe

def best (l : Log b) := l.solve.choose
def y (l : Log b) := l.solve.choose_spec.choose
def value (l : Log b) := l.solve.choose_spec.choose_spec.choose
def gap (l : Log b) := l.h.gap b.f b.D l.best l.value

omit [BorelSpace E] in
theorem sol (l : Log b) : l.h.Solution b.f l.best l.y l.value :=
  l.solve.choose_spec.choose_spec.choose_spec

omit [BorelSpace E] in
theorem zero (l : Log b) {x : E} (h : (x,0) ∈ l.h.eval) : l.gap ≤ 0 := by
  simpa [gap] using History.slack (D := b.D) l.sol h

def seed (b : Data μ p) (g : E) (hg : Supports b.f b.C b.x g ∧ ‖g‖ ≤ b.G) : Log b where
  h := ⟨cube b.x b.D,{(b.x,g)},∅,b.x,g⟩
  valid := by
    refine ⟨?_,rfl,b.diam,?_,by simp,?_⟩
    · intro a ha
      exact cubeLower (by rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev]; exact b.diam _ ha)
    · rintro _ rfl
      exact ⟨b.start,hg⟩
    · rintro _ rfl
      exact subset_convexHull ℝ _ (mem_insert _ _)
  orig := rfl
  box := rfl
  fe := finite_singleton _
  fl := finite_empty
end Log

structure Region (b : Data μ p) where
  X : Set E
  z : E
  δ : ℝ
  solid : Solid μ X
  center : Center μ p X z
  outer : X ⊆ cube b.x (2*b.D)
  pos : 0 < δ
  le : δ ≤ b.D

namespace Region
variable (r : Region b)
def Q (l : Log b) := directions (body r.X r.δ) l.archive r.z (-1)
def P (l : Log b) := directions (body r.X r.δ) l.archive r.z (p.α/2)
def far (l : Log b) := (directions (body r.X r.δ) l.archive r.z p.threshold).Nonempty
def near (l : Log b) (x : E) :=
  x ∈ convexHull ℝ l.archive ∧ ∃ v ∈ body r.X r.δ, x = r.z + p.α • v

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem outerBall : r.X ⊆ Metric.closedBall b.x (2*b.D*√p.d) := by
  rw [← b.dim]
  exact r.outer.trans (cubeUpper (by linarith [b.hd]))

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem innerQ (l : Log b) : Metric.closedBall (0:E) (4*b.D*√p.d)⁻¹ ⊆ r.Q l := by
  have hd : 1 ≤ √p.d := one_le_sqrt.mpr (by exact_mod_cast p.dim)
  have hD := b.hd
  have hb (x) (hx : x ∈ r.X) : ‖x-b.x‖ ≤ 2*b.D*√p.d := by
    rw [← dist_eq_norm]; exact r.outerBall hx
  refine sandwich r.pos.le (by positivity) (by nlinarith [r.le]) ?_ ?_
  · intro x hx y hy
    rw [← sub_sub_sub_cancel_right x y b.x]
    exact (norm_sub_le _ _).trans (by linarith [hb x hx,hb y hy])
  · intro a ha
    rw [← sub_sub_sub_cancel_right a r.z b.x]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_sub_rev a b.x]
    nlinarith [b.diam a (l.subset ha),hb _ r.center.mem]

omit [BorelSpace E] in
theorem qpos (l : Log b) : 0 < μ.real (r.Q l) := by
  have hd := p.dim
  have hD := b.hd
  exact positive (dirCompact r.pos) (by positivity) (r.innerQ l)

theorem compare (l : Log b) (h : r.far l) :
    (p.α/p.divisor)^p.d * μ.real (r.Q l) ≤ μ.real (r.P l) :=
  directionVolume b.dim h.choose_spec (dirCompact r.pos)

theorem psolid (l : Log b) (h : r.far l) : Solid μ (r.P l) := by
  have ha := p.constants.1
  have hdv := p.divisorPos
  have hq := r.qpos l
  exact ⟨dirCompact r.pos,dirConvex,lt_of_lt_of_le (by positivity) (r.compare l h)⟩

def halve : Region b := {r with δ := r.δ/2, pos := half_pos r.pos, le := by linarith [r.pos,r.le]}

def recenter (u : E) (t : ℝ) (hu : u ≠ 0) (ht : 0 ≤ t) (h : t ≤ p.α*spanWidth r.X u)
    {y : E} (cy : Center μ p (retain r.X r.z u t) y) :
    Region b :=
  let hc := (cut r.solid r.center hu ht h).1
  ⟨_,y,r.δ,hc,cy,
    fun _ hx => r.outer hx.1,r.pos,r.le⟩

def seed (b : Data μ p) {y : E} (cy : Center μ p (cube b.x (2*b.D)) y) : Region b :=
  ⟨_,y,b.D,cubeSolid _ (by linarith [b.hd]),cy,Subset.rfl,b.hd,le_rfl⟩

def start (b : Data μ p) : Region b :=
  let hc := cubeSolid (μ := μ) b.x (show 0 < 2*b.D by linarith [b.hd])
  ⟨_,(b.centers _ hc).choose,b.D,hc,(b.centers _ hc).choose_spec,Subset.rfl,b.hd,le_rfl⟩
end Region
end Lemmata.LogarithmicLinearOracleComplexity.PDL
