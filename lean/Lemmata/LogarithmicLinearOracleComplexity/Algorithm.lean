module
public import Lemmata.LogarithmicLinearOracleComplexity.State
@[expose] public section
noncomputable section
open Set MeasureTheory Module Real
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.PDL
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : Parameters}
  {b : Data μ p}

variable {r r' : Region b} {l l' : Log b} {i j : ℕ}

omit [BorelSpace E] [MeasurableSpace E] [FiniteDimensional ℝ E] in
theorem unit {g : E} (h : g ≠ 0) : ‖radial 1 g‖ = 1 ∧ g = ‖g‖ • radial 1 g := by
  have hn := norm_ne_zero_iff.mpr h
  simp [radial,norm_smul,smul_smul,hn]

/-- One iteration. The last two indices count the two kinds of calls,
including repetitions. All admissible oracle replies are allowed. -/
inductive Move (r : Region b) (l : Log b) : Region b → Log b → ℕ → ℕ → Prop
  | zero {x} (hx : r.near l x) (hg : Supports b.f b.C x 0 ∧ ‖(0:E)‖ ≤ b.G) :
      Move r l r (l.addFO x 0 hx.1 hg) 1 0
  | objective {x g u} (hx : r.near l x) (hg : Supports b.f b.C x g ∧ ‖g‖ ≤ b.G)
      (hn : ‖u‖ = 1) (he : g = ‖g‖ • u) (ng : g ≠ 0) (nu : u ≠ 0)
      (test : max 0 ⟪u,x-r.z⟫ ≤ p.α*spanWidth r.X u)
      {y : E} (cy : Center μ p (retain r.X r.z u (max 0 ⟪u,x-r.z⟫)) y) :
      Move r l (r.recenter u _ nu (le_max_left _ _) test cy) (l.addFO x g hx.1 hg) 1 0
  | halve {x g u} (hx : r.near l x) (hg : Supports b.f b.C x g ∧ ‖g‖ ≤ b.G)
      (hn : ‖u‖ = 1) (he : g = ‖g‖ • u) (ng : g ≠ 0)
      (test : p.α*spanWidth r.X u < ⟪u,x-r.z⟫) :
      Move r l r.halve (l.addFO x g hx.1 hg) 1 0
  | support {q a} (hf : r.far l) (hc : Center μ p (r.P l) q) (ha : Atom b.C q a)
      (test : p.α/2 ≤ ⟪q,a-r.z⟫) (hn : -q ≠ 0) (ht : 0 ≤ p.α*spanWidth r.X (-q))
      {y : E} (cy : Center μ p (retain r.X r.z (-q) 0) y) :
      Move r l (r.recenter (-q) 0 hn le_rfl ht cy) (l.addLM q a ha) 0 1
  | fail {q a} (hf : r.far l) (hc : Center μ p (r.P l) q) (ha : Atom b.C q a)
      (test : ⟪q,a-r.z⟫ < p.α/2) : Move r l r (l.addLM q a ha) 0 1

theorem available (r : Region b) (l : Log b) : ∃ r' l' i j, Move r l r' l' i j := by
  have hp := p.constants.1
  have hA : l.archive.Finite := (l.fl.image _).insert _
  rcases witnesses r.solid.compact r.solid.convex ⟨_,r.center.mem⟩ r.pos.le hA hp r.z with
    ⟨x,hx,hv⟩|hf
  · have near : r.near l x := ⟨hx,hv⟩
    obtain ⟨g,hg⟩ := b.oracle x (convexHull_min l.subset b.convex hx)
    by_cases ng : g = 0
    · subst g; exact ⟨_,_,_,_,.zero near hg⟩
    obtain ⟨hn,he⟩ := unit ng
    let u := radial 1 g
    have hu : u ≠ 0 := norm_ne_zero_iff.mp (by change ‖radial 1 g‖ ≠ 0; rw [hn]; norm_num)
    obtain ⟨_,_,_,_,_,hw,_⟩ := extrema r.solid hu
    rcases le_or_gt ⟪u,x-r.z⟫ (p.α*spanWidth r.X u) with ht|ht
    · have test := max_le (by positivity : 0 ≤ p.α*spanWidth r.X u) ht
      obtain ⟨_,cy⟩ := b.centers _ (cut r.solid r.center hu (le_max_left _ _) test).1
      exact ⟨_,_,_,_,.objective near hg hn he ng hu test cy⟩
    · exact ⟨_,_,_,_,.halve near hg hn he ng ht⟩
  · obtain ⟨v,hv⟩ := hf
    have hf : r.far l := ⟨v,hv.1,fun a ha => p.weaker (hv.2 a ha) hp.le⟩
    obtain ⟨q,hq⟩ := b.centers _ (r.psolid l hf)
    obtain ⟨a,ha,hm⟩ := b.compact.exists_isMinOn ⟨_,b.start⟩
      (show Continuous (fun x => ⟪q,x⟫) by fun_prop).continuousOn
    have atom : Atom b.C q a := ⟨ha,fun _ h => hm h⟩
    rcases le_or_gt (p.α/2) ⟪q,a-r.z⟫ with ht|ht
    · have hq' : -q ≠ 0 := by
        intro h
        rw [neg_eq_zero.mp h,inner_zero_left] at ht
        linarith
      obtain ⟨_,_,_,_,_,hw,_⟩ := extrema r.solid hq'
      have test : 0 ≤ p.α*spanWidth r.X (-q) := by positivity
      obtain ⟨_,cy⟩ := b.centers _ (cut r.solid r.center hq' le_rfl test).1
      exact ⟨_,_,_,_,.support hf hq atom ht hq' test cy⟩
    · exact ⟨_,_,_,_,.fail hf hq atom ht⟩

theorem Move.extendsLog (m : Move r l r' l' i j) :
    l.h.eval ⊆ l'.h.eval ∧ l.h.lmo ⊆ l'.h.lmo ∧ i+j = 1 := by
  cases m <;> simp [Log.addFO,Log.addLM]

theorem Move.step (m : Move r l r' l' i j) {L : Log b}
    (ev : l'.h.eval ⊆ L.h.eval) (lm : l'.h.lmo ⊆ L.h.lmo) :
    L.h.Step p.α r.X r.δ r'.X r'.δ := by
  cases m with
  | zero | fail => exact .failed
  | objective hx hg hn he _ _ _ _ =>
    exact .objective (ev (mem_insert _ _)) hn he
  | @halve x g u hx hg hn he _ ht =>
    have hu : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
    obtain ⟨_,_,_,_,_,_,hw⟩ := extrema r.solid hu
    have h := nearOffset p.constants.1.le
      ((width r.pos.le).mpr ⟨fun a ha b hb => (hw a ha b hb).trans
        (le_max_left _ r.δ), by rw [hn,mul_one]; exact le_max_right _ _⟩) hx.2
    have hlt : spanWidth r.X u < r.δ := by
      by_contra! hle
      rw [max_eq_left hle] at h
      exact ht.not_ge h
    rw [max_eq_right hlt.le] at h
    exact .halve (ev (mem_insert _ _)) he (hw _ r.center.mem) hlt h
  | @support q a hf hc ha ht hn h _ cy =>
    have eq : (r.recenter (-q) 0 hn le_rfl h cy).X = {y ∈ r.X | 0 ≤ ⟪q,y-r.z⟫} := by
      change retain _ _ _ _ = _
      simp [retain,inner_neg_left]
    rw [eq]
    exact .support (lm (mem_insert _ _)) ((width r.pos.le).mp hc.mem.1).2 ht

/-- Finite executions, indexed by actual counters. A zero gradient
forces zero gap, so no additional iteration is permitted. -/
inductive Run (b : Data μ p) (ε : ℝ) : Region b → Log b → ℕ → ℕ → Prop
  | seed {y : E} (cy : Center μ p (cube b.x (2*b.D)) y) {g} (hg : Supports b.f b.C b.x g ∧ ‖g‖ ≤ b.G) :
      Run b ε (Region.seed b cy) (Log.seed b g hg) 1 0
  | more {r r' : Region b} {l l' : Log b} {F N i j : ℕ}
      (pre : Run b ε r l F N) (go : ε < l.gap) (m : Move r l r' l' i j) :
      Run b ε r' l' (F+i) (N+j)

variable {ε : ℝ} {F N : ℕ}

theorem Run.ball (h : Run b ε r l F N) {t : ℝ} (he : 0 < t) {L : Log b}
    (gap : t ≤ L.gap) (ev : l.h.eval ⊆ L.h.eval) (lm : l.h.lmo ⊆ L.h.lmo) :
    History.protectedBall L.y p.α (t/(4*b.G)) r.X r.δ := by
  have hg := b.hg
  have hr : 0 < t/(4*b.G) := by positivity
  have h₁ : 4*(t/(4*b.G))*b.G ≤ L.gap := by
    rw [show 4*(t/(4*b.G))*b.G = t by field_simp]
    exact gap
  obtain ⟨ha,ha',_⟩ := p.constants
  induction h with
  | seed =>
    have hd := (History.certificate L.valid L.sol b.start).2.2.2
    have hD : 4*(t/(4*b.G)) ≤ b.D := le_of_mul_le_mul_right (h₁.trans hd) hg
    have hy : L.y ∈ cube b.x b.D := L.box ▸ L.sol.feasible.1.1
    exact ⟨by change t/(4*b.G) ≤ b.D; linarith,
      fun y h => cubeMargin hy (by nlinarith)⟩
  | more _ _ m ih =>
    exact History.preserve L.valid L.sol hr hg h₁ ha ha' (m.step ev lm)
      (ih (m.extendsLog.1.trans ev) (m.extendsLog.2.1.trans lm))
end Lemmata.LogarithmicLinearOracleComplexity.PDL
