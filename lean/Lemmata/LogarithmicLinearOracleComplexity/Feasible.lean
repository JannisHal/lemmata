module
public import Lemmata.LogarithmicLinearOracleComplexity.Certificate
public import Lemmata.LogarithmicLinearOracleComplexity.Phases

/-! Section 3: finite prefixes, termination, and explicit bounds including
initialization and the final call. -/
@[expose] public section
noncomputable section
open Real MeasureTheory Module
namespace Lemmata.LogarithmicLinearOracleComplexity
namespace Parameters

variable (p : Parameters)
def halves (D r : ℝ) := log (D/r)/log 2
def foLimit (D r : ℝ) := 1 + p.cutLimit D r + halves D r
def linearLimit (D r : ℝ) := p.lmoLimit (p.cutLimit D r) (halves D r)

theorem lmoMono {j h j' h' : ℝ} (hj : j ≤ j') (hh : h ≤ h') :
    p.lmoLimit j h ≤ p.lmoLimit j' h' := by
  obtain ⟨ha, ha', hb, _, _⟩ := p.constants
  have h₁ := log_nonneg ((le_div_iff₀ ha).mpr (by linarith [p.divisorBounds.1]) : 1 ≤ p.divisor/p.α)
  have h₂ : 0 ≤ log p.k := log_nonneg (le_add_of_nonneg_right
    (div_nonneg (Nat.cast_nonneg _) p.depth.le))
  have h₃ : 0 ≤ log 2 := log_nonneg (by norm_num)
  have ho : 0 ≤ p.overhead := by unfold overhead; positivity
  unfold lmoLimit
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) ho)
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right hj h₂)) (mul_le_mul_of_nonneg_right hh h₃)) (by positivity))
end Parameters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : Parameters} {D G ε : ℝ}
  {C : Set E} {f : E → ℝ}

/-- State recorded after n loop passes. The seed evaluation is counted. -/
structure Record (E : Type*) where
  hist : History E
  best : E
  lp : E
  value : ℝ
  fo : ℕ
  lmo : ℕ

namespace Record
def gap (s : Record E) (f : E → ℝ) (D : ℝ) :=
  s.hist.gap f D s.best s.value

/-- Geometric data needed for an unfinished prefix. In particular no
lower bound on the final primal volume or on δ is assumed. -/
structure Prefix (s : Record E) (p : Parameters) (μ : Measure E) (D : ℝ) (n : ℕ) where
  X : ℕ → Set E
  δ : ℕ → ℝ
  start : δ 0 = D
  box : ∀ a ∈ s.hist.box, ∀ b : E, ‖b-a‖ ≤ D → b ∈ X 0
  steps : ∀ i < n, s.hist.Step p.α (X i) (δ i) (X (i+1)) (δ (i+1))
  J : ℕ
  H : ℕ
  scale : δ n = D / 2^H
  Q₀ : Set E
  Q : Set E
  phases : Phases μ p (X 0) Q₀ (X n) Q J H s.lmo
  compactX : IsCompact (X n)
  compactQ : IsCompact Q
  outer : X 0 ⊆ Metric.closedBall s.hist.x₀ (2*D*√p.d)
  initial : Q₀ ⊆ Metric.closedBall 0 D⁻¹
  inner : Metric.closedBall 0 (4*D*√p.d)⁻¹ ⊆ Q
  calls : s.fo ≤ 1 + J + H

variable {s : Record E} {n : ℕ}

theorem prefixBounds (h : s.Prefix p μ D n)
    (hd : finrank ℝ E = p.d) (hD : 0 < D) (hG : 0 < G) (he : 0 < ε)
    (v : s.hist.Valid C f D G) (sol : s.hist.Solution f s.best s.lp s.value)
    (openGap : ε < s.gap f D) :
    (s.fo : ℝ) ≤ p.foLimit D (ε/(4*G)) ∧ (s.lmo : ℝ) ≤ p.linearLimit D (ε/(4*G)) := by
  let r := ε/(4*G)
  have hr : 0 < r := by unfold r; positivity
  have heq : 4*r*G = ε := by unfold r; field_simp
  have ha := p.constants.1
  have hd' := p.dim
  obtain ⟨hs,hball⟩ := History.commonBall v sol hr hG (heq.le.trans openGap.le)
    ha p.constants.2.1 h.X h.δ h.box h.start n h.steps
  rw [h.scale] at hs
  obtain ⟨_,_,hx,hq,_⟩ := (h.phases.trace hd).telescope
  have lower : Metric.closedBall s.lp (p.α*r/2) ⊆ h.X n := by
    intro b hb
    rw [Metric.mem_closedBall, dist_eq_norm] at hb
    exact hball b hb
  have h₁ := volumeRatio μ (by positivity) (by positivity) hx h.outer lower h.compactX
  have h₂ := volumeRatio μ (by positivity) (by positivity) hq h.initial h.inner h.compactQ
  rw [hd, show 2*D*√p.d/(p.α*r/2) = 4*D*√p.d/(p.α*r) by ring] at h₁
  rw [hd, show D⁻¹ / (4*D*√p.d)⁻¹ = 4*√p.d by field_simp] at h₂
  obtain ⟨hj,hh,hn⟩ := (h.phases.trace hd).bounds hr h₁ h₂ hs
  have calls : (s.fo : ℝ) ≤ 1 + (h.J : ℝ) + h.H := by exact_mod_cast h.calls
  exact ⟨calls.trans (add_le_add (add_le_add le_rfl hj) hh), hn.trans (p.lmoMono hj hh)⟩

/-- The feasible-query theorem for traces satisfying the geometric interfaces.
A run can be padded with its last record. Only prefixes with gap > ε
need geometric data. Each counter can increase by at most one at exit. -/
theorem feasibleQueries (hd : finrank ℝ E = p.d) (hD : 0 < D) (hG : 0 < G) (he : 0 < ε)
    (run : ℕ → Record E)
    (valid : ∀ n, (run n).hist.Valid C f D G)
    (sol : ∀ n, (run n).hist.Solution f (run n).best (run n).lp (run n).value)
    (init : (run 0).fo = 1 ∧ (run 0).lmo = 0)
    (inc : ∀ n, (run (n+1)).fo ≤ (run n).fo + 1 ∧ (run (n+1)).lmo ≤ (run n).lmo + 1)
    (progress : ∀ n, ε < (run n).gap f D →
      n < (run n).fo + (run n).lmo ∧ Nonempty ((run n).Prefix p μ D n)) :
    ∃ n, (∀ i < n, ε < (run i).gap f D) ∧ (run n).best ∈ C ∧
      (run n).best ∈ convexHull ℝ (insert (run n).hist.x₀ (Prod.snd '' (run n).hist.lmo)) ∧
      (∀ a ∈ C, f (run n).best - f a ≤ (run n).gap f D) ∧ (run n).gap f D ≤ ε ∧
      ((run n).fo : ℝ) ≤ max 1 (p.foLimit D (ε/(4*G)) + 1) ∧
      ((run n).lmo : ℝ) ≤ max 0 (p.linearLimit D (ε/(4*G)) + 1) := by
  classical
  have bound (i : ℕ) (hi : ε < (run i).gap f D) :=
    prefixBounds (progress i hi).2.some hd hD hG he (valid i) (sol i) hi
  have stop : ∃ n, (run n).gap f D ≤ ε := by
    obtain ⟨m,hm⟩ := exists_nat_gt (p.foLimit D (ε/(4*G)) + p.linearLimit D (ε/(4*G)))
    refine ⟨m, le_of_not_gt fun h => ?_⟩
    have hc : (m:ℝ) < (run m).fo + ((run m).lmo:ℝ) := by exact_mod_cast (progress m h).1
    exact hm.not_ge (hc.le.trans (add_le_add (bound m h).1 (bound m h).2))
  let n := Nat.find stop
  have before (i : ℕ) (hi : i < n) : ε < (run i).gap f D :=
    lt_of_not_ge (Nat.find_min stop hi)
  have cert {a : E} (ha : a ∈ C) := History.certificate (valid n) (sol n) ha
  have h := cert ((valid n).fo _ (valid n).init).1
  refine ⟨n,before,h.1,h.2.1,fun a ha => (cert ha).2.2.1,Nat.find_spec stop,?_⟩
  cases hn : n with
  | zero => simp [init.1, init.2]
  | succ i =>
    have b := bound i (before i (by omega))
    have h₁ : ((run (i+1)).fo : ℝ) ≤ (run i).fo + (1:ℝ) := by exact_mod_cast (inc i).1
    have h₂ : ((run (i+1)).lmo : ℝ) ≤ (run i).lmo + (1:ℝ) := by exact_mod_cast (inc i).2
    exact ⟨le_max_of_le_right (h₁.trans (add_le_add b.1 le_rfl)),
      le_max_of_le_right (h₂.trans (add_le_add b.2 le_rfl))⟩
end Record
end Lemmata.LogarithmicLinearOracleComplexity
