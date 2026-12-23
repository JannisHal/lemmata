module
public import Lemmata.LogarithmicLinearOracleComplexity.Centerpoint
public import Lemmata.LogarithmicLinearOracleComplexity.Cone
@[expose] public section
noncomputable section
open Set MeasureTheory Module Real
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.PDL
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : Parameters}
  {b : Data μ p}

variable {r r' : Region b} {l l' : Log b} {F N i j : ℕ} {ε : ℝ}

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- A feasible primal-dual pair gives the witness required by Move.
Only the geometric test may have a nonzero gap. -/
theorem Region.witnessOfGap {x q : E} {t m : ℝ} (hx : x ∈ convexHull ℝ l.archive)
    (primal : cone r.X r.δ (x-r.z) t)
    (dual : q ∈ directions (body r.X r.δ) l.archive r.z m)
    (gap : t-m ≤ if p.relaxed then p.α/4 else 0) :
    (t ≤ p.α ∧ r.near l x) ∨ (p.α < t ∧ r.far l) := by
  rcases le_or_gt t p.α with ht|ht
  · have c : cone r.X r.δ (x-r.z) p.α := by
      obtain ⟨a,b,y,hy,w,hw,v,ha,hb,hs,hv,h⟩ := primal
      exact ⟨a,b+(p.α-t),y,hy,w,hw,v,ha,by linarith,by linarith,
        hv.trans (mul_le_mul_of_nonneg_left (by linarith) r.pos.le),h⟩
    obtain ⟨s,hs,eq⟩ := (cone_iff r.solid.convex ⟨_,r.center.mem⟩ r.pos.le p.constants.1.le).mp c
    exact .inl ⟨ht,hx,s,hs,by rw [← eq,add_sub_cancel]⟩
  · refine .inr ⟨ht,q,dual.1,fun a ha => le_trans ?_ (dual.2 a ha)⟩
    unfold Parameters.threshold
    split <;> rename_i h <;> simp [h] at gap <;> linarith

/-- Decreasing the stopping tolerance preserves all choices already made. -/
theorem Run.resume {η : ℝ} (h : Run b ε r l F N) (hle : η ≤ ε) :
    Run b η r l F N := by
  induction h with
  | seed cy hg => exact .seed cy hg
  | more _ go m ih => exact .more ih (hle.trans_lt go) m

theorem Move.monotone (m : Move r l r' l' i j) : l'.gap ≤ l.gap := by
  refine History.gap_mono l.sol l'.sol m.extendsLog.1 ?_ (l'.orig.trans l.orig.symm) ?_
  · intro y hy
    refine ⟨?_,fun a ha => hy.2 a (m.extendsLog.2.1 ha)⟩
    rw [l.box,← l'.box]; exact hy.1
  · cases m <;> rfl

theorem Run.preserves (h : Run b ε r l F N) {x : E} (hx : x ∈ b.C)
    (opt : ∀ a ∈ b.C, b.f x ≤ b.f a) : x ∈ r.X := by
  induction h with
  | seed =>
    exact cubeLower (by rw [Metric.mem_closedBall,dist_eq_norm,norm_sub_rev]; linarith [b.diam x hx,b.hd])
  | more _ _ m ih =>
    cases m with
    | fail | zero | halve => exact ih
    | objective hn hg _ he ng _ _ _ =>
      exact ⟨ih,objectiveRetains hg.1 he ng hx
        (opt _ (convexHull_min (Log.subset _) b.convex hn.1))⟩
    | support hf hc ha ht _ _ _ =>
      refine ⟨ih,?_⟩
      rw [inner_neg_left,neg_nonpos]
      exact supportRetains ha ((by linarith [p.constants.1] : 0 ≤ p.α/2).trans ht) _ hx

omit [BorelSpace E] in
theorem Log.zeroExact {x : E} (h : (x,0) ∈ l.h.eval) :
    l.gap = 0 ∧ b.f x = b.f l.best ∧ ∀ a ∈ b.C, b.f x ≤ b.f a := by
  have hx : Supports b.f b.C x 0 := (l.valid.fo _ h).2.1
  have hl := (History.certificate l.valid l.sol b.start).1
  have h₀ := (History.certificate l.valid l.sol hl).2.2.1
  rw [sub_self] at h₀
  exact ⟨le_antisymm (l.zero h) h₀,le_antisymm (zeroGradient hx _ hl)
    (l.sol.least _ h),zeroGradient hx⟩

def Poly (X : Set E) := ∃ (ι : Type) (_ : Finite ι) (u : ι → E) (h : ι → ℝ),
  X = {y | rows u h 1 y}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem Poly.cut {X : Set E} (h : Poly X) (z u : E) (t : ℝ) : Poly (retain X z u t) := by
  obtain ⟨ι,hi,f,g,rfl⟩ := h
  refine ⟨Option ι,inferInstance,fun i => i.elim u f,fun i => i.elim (t+⟪u,z⟫) g,?_⟩
  ext x
  simp [rows,retain,inner_sub_right,Option.forall,and_comm]

omit [MeasurableSpace E] [BorelSpace E] in
theorem polyCube (z : E) (D : ℝ) : Poly (cube z D) := by
  let e := stdOrthonormalBasis ℝ E
  let f := Sum.elim (fun i => e i) (fun i => -e i)
  refine ⟨_,inferInstance,f,fun i => D+⟪f i,z⟫,?_⟩
  ext x
  simp only [cube,rows,mem_ofPred_eq,one_mul,Sum.forall,f,Sum.elim_inl,Sum.elim_inr,
    inner_neg_left,abs_le,inner_sub_right]
  constructor
  · intro h
    exact ⟨fun i => by unfold e; linarith [(h i).2],fun i => by unfold e; linarith [(h i).1]⟩
  · rintro ⟨h₁,h₂⟩ i
    unfold e at h₁ h₂
    constructor <;> linarith [h₁ i,h₂ i]

theorem Run.poly (h : Run b ε r l F N) : Poly r.X := by
  induction h with
  | seed => exact polyCube _ _
  | more _ _ m ih =>
    cases m with
    | fail | zero | halve => exact ih
    | objective | support => exact ih.cut _ _ _

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem Log.weights {x : E} (hx : x ∈ convexHull ℝ l.archive)
    (hf : l.archive.Finite := (l.fl.image _).insert _) :
    ∃ w : E → ℝ, (∀ a ∈ hf.toFinset, 0 ≤ w a) ∧ ∑ a ∈ hf.toFinset, w a = 1 ∧
      ∑ a ∈ hf.toFinset, w a • a = x := by
  exact Finset.mem_convexHull'.mp (by simpa using hx : x ∈ convexHull ℝ (hf.toFinset : Set E))

/-- The conic problem for a reachable region has an attained common
primal and dual value. The rows are finite by Run.poly. -/
theorem Run.test (h : Run b ε r l F N) :
    Poly r.X ∧ ∃ t,
    IsLeast {s | ∃ x ∈ convexHull ℝ l.archive, cone r.X r.δ (x-r.z) s} t ∧
      IsGreatest {s | (directions (body r.X r.δ) l.archive r.z s).Nonempty} t :=
  ⟨h.poly,duality r.solid.compact r.solid.convex ⟨_,r.center.mem⟩ r.pos
    ((l.fl.image _).insert _) ⟨_,mem_insert _ _⟩ _⟩

/-- Feasible first-order queries, with existence and both oracle bounds. -/
theorem feasibleQueries (b : Data μ p) (he : 0 < ε) (hlt : ε < b.D*b.G) :
    ∃ r l F N, Run b ε r l F N ∧
    (∃ g, (l.best,g) ∈ l.h.eval) ∧ l.best ∈ b.C ∧
    l.best ∈ convexHull ℝ (insert b.x (Prod.snd '' l.h.lmo)) ∧
    (∀ a ∈ b.C, b.f l.best - b.f a ≤ l.gap) ∧ l.gap ≤ ε ∧
    (F:ℝ) ≤ p.foConst*p.d*log (2*p.d*b.D*b.G/ε) ∧
    (N:ℝ) ≤ p.lmoConst*p.d^2*log (2*p.d)*log (2*p.d*b.D*b.G/ε) := by
  obtain ⟨r,l,F,N,h,stop⟩ := (termination b he).1
  exact ⟨r,l,F,N,h,h.correct he hlt stop⟩
end Lemmata.LogarithmicLinearOracleComplexity.PDL
