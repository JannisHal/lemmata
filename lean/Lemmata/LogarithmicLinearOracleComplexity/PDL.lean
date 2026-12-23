module
public import Lemmata.LogarithmicLinearOracleComplexity.Ledger

/-! Termination and complexity of PDL from the one-step rules. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Module Real
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.PDL
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : Parameters}
  {b : Data μ p}

variable {r : Region b} {l : Log b} {F N : ℕ} {ε : ℝ}

def first (b : Data μ p) (ε : ℝ) :=
  max 1 (p.foLimit b.D (ε/(4*b.G)) + 1)
def linear (b : Data μ p) (ε : ℝ) :=
  max 0 (p.linearLimit b.D (ε/(4*b.G)) + 1)

theorem Run.boundsOpen (run : Run b ε r l F N) (he : 0 < ε) {t : ℝ} (ht : 0 < t) (gap : t ≤ l.gap) :
    (F:ℝ) ≤ p.foLimit b.D (t/(4*b.G)) ∧ (N:ℝ) ≤ p.linearLimit b.D (t/(4*b.G)) := by
  obtain ⟨Q,hQ,⟨a⟩⟩ := run.ledger he (ht.trans_le gap)
  have hd := p.dim
  have ha := p.constants.1
  have hg := b.hg
  have hD := b.hd
  let ρ := t/(4*b.G)
  have hr : 0 < ρ := by unfold ρ; positivity
  obtain ⟨hs,hball⟩ := run.ball ht gap Subset.rfl Subset.rfl
  rw [a.scale] at hs
  have lower : Metric.closedBall l.y (p.α*ρ/2) ⊆ r.X := by
    intro x hx
    rw [Metric.mem_closedBall,dist_eq_norm] at hx
    exact hball x hx
  have h₁ := volumeRatio μ (by positivity) (by positivity) r.solid.pos
    (Region.start b).outerBall lower r.solid.compact
  have h₂ := volumeRatio μ (by positivity) (by positivity) (r.qpos l)
    hQ (r.innerQ l) (dirCompact r.pos)
  rw [b.dim,show 2*b.D*√p.d/(p.α*ρ/2) = 4*b.D*√p.d/(p.α*ρ) by ring] at h₁
  rw [b.dim,show b.D⁻¹/(4*b.D*√p.d)⁻¹ = 4*√p.d by field_simp] at h₂
  obtain ⟨hj,hh,hn⟩ := a.finish.bounds hr h₁ h₂ hs
  have calls : (F:ℝ) ≤ 1 + (a.J:ℝ) + a.H := by exact_mod_cast a.fo
  exact ⟨calls.trans (add_le_add (add_le_add le_rfl hj) hh), hn.trans (p.lmoMono hj hh)⟩

theorem Run.bounds (run : Run b ε r l F N) (he : 0 < ε) :
    (F:ℝ) ≤ first b ε ∧ (N:ℝ) ≤ linear b ε := by
  cases run with
  | seed => simp [first,linear]
  | @more _ _ _ _ f n i j pre go m =>
    have h := pre.boundsOpen he he go.le
    have := m.extendsLog.2.2
    have hi : (i:ℝ) ≤ 1 := by exact_mod_cast (show i ≤ 1 by omega)
    have hj : (j:ℝ) ≤ 1 := by exact_mod_cast (show j ≤ 1 by omega)
    push_cast
    exact ⟨le_max_of_le_right (add_le_add h.1 hi),le_max_of_le_right (add_le_add h.2 hj)⟩

/-- All terminal runs, independently of oracle ties and witness choices. -/
theorem Run.correct (run : Run b ε r l F N) (he : 0 < ε) (hlt : ε < b.D*b.G)
    (stop : l.gap ≤ ε) :
    (∃ g, (l.best,g) ∈ l.h.eval) ∧ l.best ∈ b.C ∧
    l.best ∈ convexHull ℝ (insert b.x (Prod.snd '' l.h.lmo)) ∧
    (∀ a ∈ b.C, b.f l.best - b.f a ≤ l.gap) ∧ l.gap ≤ ε ∧
    (F:ℝ) ≤ p.foConst*p.d*log (2*p.d*b.D*b.G/ε) ∧
    (N:ℝ) ≤ p.lmoConst*p.d^2*log (2*p.d)*log (2*p.d*b.D*b.G/ε) := by
  have h := History.certificate l.valid l.sol b.start
  have rates := p.feasibleRate b.hd b.hg he hlt
  have count := run.bounds he
  exact ⟨l.sol.best,h.1,by rw [← l.orig]; exact h.2.1,
    fun _ ha => (History.certificate l.valid l.sol ha).2.2.1,stop,
    count.1.trans rates.1,count.2.trans rates.2⟩

/-- Every unfinished execution can be continued, and all executions
have a uniform finite length bound. -/
theorem termination (b : Data μ p) (he : 0 < ε) :
    (∃ r l F N, Run b ε r l F N ∧ l.gap ≤ ε) ∧
    ∃ B : ℕ, ∀ r l F N, Run b ε r l F N → F+N < B := by
  obtain ⟨B,hB⟩ := exists_nat_gt (first b ε + linear b ε)
  have bound (r l F N) (h : Run b ε r l F N) : F+N < B := by
    have hb := h.bounds he
    exact_mod_cast (add_le_add hb.1 hb.2).trans_lt hB
  refine ⟨?_,B,bound⟩
  by_contra! h
  have all (n : ℕ) : ∃ r l F N, Run b ε r l F N ∧ F+N = n+1 := by
    induction n with
    | zero =>
      obtain ⟨g,hg⟩ := b.oracle _ b.start
      exact ⟨_,_,_,_,.seed (Region.start b).center hg,rfl⟩
    | succ n ih =>
      obtain ⟨r,l,F,N,run,count⟩ := ih
      obtain ⟨r',l',i,j,m⟩ := available r l
      have := m.extendsLog.2.2
      exact ⟨_,_,_,_,.more run (h _ _ _ _ run) m,by omega⟩
  obtain ⟨r,l,F,N,run,count⟩ := all B
  have := bound _ _ _ _ run
  omega
end Lemmata.LogarithmicLinearOracleComplexity.PDL
