module
public import Lemmata.LogarithmicLinearOracleComplexity.Algorithm
@[expose] public section
noncomputable section
open Set MeasureTheory Module Real
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.PDL
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : Parameters}
  {b : Data μ p}

variable {r : Region b} {l : Log b} {F N : ℕ}

/-- The current block starts with relaxed volume V. k calls have been
made in it, M in completed blocks. The last field composes any continuation
with the completed blocks. -/
structure Ledger (X₀ Q₀ : ℝ) (r : Region b) (l : Log b) (F N : ℕ) where
  J : ℕ
  H : ℕ
  M : ℕ
  k : ℕ
  V : ℝ
  scale : r.δ = b.D/2^H
  fo : F ≤ 1+J+H
  lm : N = M+k
  block : p.Block V (μ.real (r.Q l)) k
  failed : μ.real (r.P l) ≤ (1-p.β)^k*V
  join : ∀ Y W j h n, p.Trace (μ.real r.X) V Y W j h n →
    p.Trace X₀ Q₀ Y W (J+j) (H+h) (M+n)

namespace Ledger
variable {X₀ Q₀ : ℝ}
omit [BorelSpace E] in
theorem small (r : Region b) (l : Log b) : μ.real (r.P l) ≤ μ.real (r.Q l) := by
  apply measureReal_mono _ (dirCompact r.pos).measure_lt_top.ne
  exact fun _ h => ⟨h.1,fun a ha => (by linarith [p.constants.1] : (-1:ℝ) ≤ p.α/2).trans (h.2 a ha)⟩

def fresh (X₀ Q₀ : ℝ) (r : Region b) (l : Log b) (F N J H : ℕ)
    (scale : r.δ = b.D/2^H) (fo : F ≤ 1+J+H)
    (join : ∀ Y W j h n, p.Trace (μ.real r.X) (μ.real (r.Q l)) Y W j h n →
      p.Trace X₀ Q₀ Y W (J+j) (H+h) (N+n)) : Ledger X₀ Q₀ r l F N :=
  ⟨J,H,N,0,_,scale,fo,rfl,⟨r.qpos l,le_rfl,.inl rfl⟩,by simpa using small r l,join⟩

variable (a : Ledger X₀ Q₀ r l F N)
omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem finish :
    p.Trace X₀ Q₀ (μ.real r.X) (μ.real (r.Q l)) a.J a.H N := by
  simpa only [Nat.add_zero,← a.lm] using
    a.join _ _ _ _ _ (.last r.solid.pos a.block)

theorem call {q x : E} (hf : r.far l) (ha : Atom b.C q x) :
    p.Block a.V (μ.real (r.Q (l.addLM q x ha))) (a.k+1) := by
  have sub : (l.archive ⊆ (l.addLM q x ha).archive) :=
    insert_subset_insert (image_mono (subset_insert _ _))
  have hs : μ.real (r.Q (l.addLM q x ha)) ≤ μ.real (r.Q l) :=
    measureReal_mono (fun _ h => ⟨h.1,fun y hy => h.2 y (sub hy)⟩)
      (dirCompact r.pos).measure_lt_top.ne
  refine ⟨r.qpos _,hs.trans a.block.shrink,.inr
    ⟨fun i => (1-p.β)^i*a.V,by simp,fun i _ => ?_,?_⟩⟩
  · simp only [pow_succ',mul_assoc,le_refl]
  · have hdv := p.divisorPos
    have hα := p.constants.1
    exact (mul_le_mul_of_nonneg_left hs (pow_nonneg (by positivity) _)).trans
      ((r.compare l hf).trans a.failed)

def fail {q x : E} (hf : r.far l) (hc : Center μ p (r.P l) q) (ha : Atom b.C q x)
    (ht : ⟪q,x-r.z⟫ < p.α/2) : Ledger X₀ Q₀ r (l.addLM q x ha) F (N+1) := by
  have sub : l.archive ⊆ (l.addLM q x ha).archive :=
    insert_subset_insert (image_mono (subset_insert _ _))
  have hx : x ∈ (l.addLM q x ha).archive := .inr ⟨(q,x),mem_insert _ _,rfl⟩
  refine ⟨a.J,a.H,a.M,a.k+1,a.V,a.scale,a.fo,by have := a.lm; omega,a.call hf ha,?_,a.join⟩
  rw [pow_succ',mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left a.failed (by linarith [p.half]))
  have depth : p.β*μ.real (r.P l) ≤ μ.real (r.P l ∩ {v | ⟪v,x-r.z⟫ ≤ ⟪q,x-r.z⟫}) := by
    simpa only [real_inner_comm (x-r.z)] using hc.left (x-r.z)
  exact failedCut (dirCompact r.pos) (dirCompact r.pos)
    (fun _ h => ⟨h.1,fun y hy => h.2 y (sub hy)⟩)
    (F := fun v => ⟪v,x-r.z⟫) (by fun_prop) (z := q) depth
    (fun _ h => ht.trans_le (h.2 x hx))

def change {u : E} {t : ℝ} (hu : u ≠ 0) (ht : 0 ≤ t) (hs : t ≤ p.α*spanWidth r.X u)
    {y : E} (cy : Center μ p (retain r.X r.z u t) y)
    {l' : Log b} {i j : ℕ} (hi : i ≤ 1)
    (bl : p.Block a.V (μ.real (r.Q l')) (a.k+j)) :
    Ledger X₀ Q₀ (r.recenter u t hu ht hs cy) l' (F+i) (N+j) := by
  let r' := r.recenter u t hu ht hs cy
  have c := ((cut r.solid r.center hu ht hs).2 r'.z r'.center.mem).some
  have h := c.change b.dim r.pos.le (dirCompact (A := l'.archive) r.pos)
  refine fresh _ _ r' l' _ _ (a.J+1) a.H a.scale (by have := a.fo; omega) ?_
  intro Y W j' h' n tail
  have tr := a.join _ _ _ _ _ (.cut r.solid.pos bl h.1 h.2 tail)
  rw [show a.J+(j'+1) = a.J+1+j' by omega,
    show a.M+(a.k+j+n) = N+j+n by have := a.lm; omega] at tr
  exact tr

def half {x g : E} (hx : x ∈ convexHull ℝ l.archive)
    (hg : Supports b.f b.C x g ∧ ‖g‖ ≤ b.G) :
    Ledger X₀ Q₀ r.halve (l.addFO x g hx hg) (F+1) N := by
  refine fresh _ _ _ _ _ _ a.J (a.H+1) ?_ (by have := a.fo; omega) ?_
  · change r.δ/2 = _
    rw [a.scale,pow_succ]; ring
  intro Y W j h n tail
  have grow : μ.real (r.halve.Q (l.addFO x g hx hg)) ≤ 2^p.d*μ.real (r.Q l) := by
    rw [← b.dim]
    exact growthVolume (by norm_num) (dirCompact r.pos) (fun _ h => halveGrowth r.pos.le h)
  have tr := a.join _ _ _ _ _ (.halve a.block grow tail)
  rw [show a.H+(h+1) = a.H+1+h by omega,
    show a.M+(a.k+n) = N+n by have := a.lm; omega] at tr
  exact tr

include a in
theorem advance {r' : Region b} {l' : Log b} {i j : ℕ} (m : Move r l r' l' i j)
    (pos : 0 < l'.gap) : Nonempty (Ledger X₀ Q₀ r' l' (F+i) (N+j)) := by
  cases m with
  | zero hx hg =>
    exact False.elim (pos.not_ge (Log.zero _ (mem_insert _ _)))
  | objective _ _ _ _ _ hu ht cy =>
    exact ⟨a.change hu (le_max_left _ _) ht cy le_rfl a.block⟩
  | halve hx hg _ _ _ _ => exact ⟨a.half hx.1 hg⟩
  | support hf _ ha _ hn ht cy => exact ⟨a.change hn le_rfl ht cy (by decide) (a.call hf ha)⟩
  | fail hf hc ha ht => exact ⟨a.fail hf hc ha ht⟩
end Ledger

theorem Run.ledger {ε : ℝ} (h : Run b ε r l F N) (he : 0 < ε) (gap : 0 < l.gap) :
    ∃ Q : Set E, Q ⊆ Metric.closedBall 0 b.D⁻¹ ∧
      Nonempty (Ledger (μ.real (Region.start b).X) (μ.real Q) r l F N) := by
  induction h with
  | seed cy hg =>
    let l := Log.seed b _ hg
    let r := Region.seed b cy
    refine ⟨r.Q l,initialQ b.hd,⟨Ledger.fresh _ _ r l 1 0 0 0 ?_ (by decide) ?_⟩⟩
    · simp [r,Region.seed]
    · intros; simp only [zero_add]; assumption
  | more _ go m ih =>
    obtain ⟨Q,hQ,⟨a⟩⟩ := ih (he.trans go)
    exact ⟨Q,hQ,a.advance m gap⟩
end Lemmata.LogarithmicLinearOracleComplexity.PDL
