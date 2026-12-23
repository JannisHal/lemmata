module
public import Lemmata.LogarithmicLinearOracleComplexity.Directions

/-! From geometric search data to the scalar trace. No volume contraction
or expansion factor is supplied by the trace. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Module
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {X Y U V W A : Set E} {p : Parameters}
  {δ : ℝ} {z z' : E}

theorem oldWidth (hd : finrank ℝ E = p.d) (hc : Convex ℝ X)
    (hk : IsCompact X) (hk' : IsCompact Y) (hz : z ∈ Y) (hy : Y ⊆ X)
    (hx : 0 < μ.real X) (ret : p.β*μ.real X ≤ μ.real Y)
    {q : E} (hw : ∀ x ∈ Y, ∀ y ∈ Y, ⟪q,x-y⟫ ≤ 1) :
    ∀ x ∈ X, ∀ y ∈ X, ⟪q,x-y⟫ ≤ p.d/p.β := by
  let L := fun x => ⟪q,x⟫
  have hL : Continuous L := by unfold L; fun_prop
  obtain ⟨l,hl,hlo⟩ := hk.exists_isMinOn ⟨_,hy hz⟩ hL.continuousOn
  obtain ⟨u,hu,hhi⟩ := hk.exists_isMaxOn ⟨_,hy hz⟩ hL.continuousOn
  obtain ⟨v,hv,hv'⟩ := hk'.exists_isMinOn ⟨_,hz⟩ hL.continuousOn
  let w := L u - L l
  have hβ := p.depth
  have hdim := p.dim
  suffices bound : w ≤ p.d/p.β by
    intro x h₁ y h₂
    rw [inner_sub_right]
    exact (sub_le_sub (hhi h₁) (hlo h₂)).trans bound
  by_cases hp : 0 < w
  · let F := fun x => (L x - L l)/w
    have axis : Axis X F := by
      refine ⟨by unfold F; fun_prop, ?_, ⟨l,hl,by simp [F]⟩, ⟨u,hu,div_self hp.ne'⟩⟩
      intro x y t
      simp only [F,L,inner_add_right,real_inner_smul_right]
      ring
    have cover (y : E) (h : y ∈ Y) : F v ≤ F y ∧ F y ≤ F v + 1/w := by
      unfold F
      rw [← add_div]
      have h₁ : L y - L v ≤ 1 := by simpa [L,inner_sub_right] using hw _ h _ hv
      have h₂ : L v ≤ L y := hv' h
      exact ⟨div_le_div_of_nonneg_right (by linarith) hp.le,
        div_le_div_of_nonneg_right (by linarith) hp.le⟩
    have h := widthSurvives hc hk hd axis hy hx ret (by positivity) cover
    rw [div_le_div_iff₀ (by positivity) hp] at h
    exact (le_div_iff₀ hβ).mpr (by linarith)
  · exact (le_of_not_gt hp).trans (by positivity)

structure Search (μ : Measure E) (p : Parameters) (X : Set E) (z : E) (δ : ℝ)
    (V A : Set E) (n : ℕ) where
  archive : ℕ → Set E
  init : V = directions (body X δ) (archive 0) z (-1)
  last : archive n = A
  mono : Monotone archive
  compactQ : ∀ i, IsCompact (directions (body X δ) (archive i) z (-1))
  compactP : ∀ i, IsCompact (directions (body X δ) (archive i) z (p.α/2))
  positive : 0 < μ.real (directions (body X δ) A z (-1))
  far : ∀ i < n, (directions (body X δ) (archive i) z p.α).Nonempty
  fail : ∀ i, i+1 < n → ∃ (s u : E), s ∈ archive (i+1) ∧ ⟪u,s-z⟫ < p.α/2 ∧
    let P := directions (body X δ) (archive i) z (p.α/2)
    p.β * μ.real P ≤ μ.real (P ∩ {q | ⟪q,s-z⟫ ≤ ⟪u,s-z⟫})

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Search.compactEnd (s : Search μ p X z δ V A n) :
    IsCompact (directions (body X δ) A z (-1)) := by
  simpa only [s.last] using s.compactQ n

variable {n J H N : ℕ}
theorem Search.block (s : Search μ p X z δ V A n) (hd : finrank ℝ E = p.d) :
    p.Block (μ.real V) (μ.real (directions (body X δ) A z (-1))) n := by
  simp only [← s.last, s.init]
  refine searchBlock hd _ _ _ n s.mono s.compactQ s.compactP
    (by rw [s.last]; exact s.positive) s.far ?_
  intro i hi
  obtain ⟨a,u,ha,hfail,hdep⟩ := s.fail i hi
  exact ⟨fun q => ⟪q,a-z⟫,u,by fun_prop,hdep,
    fun q hq => hfail.trans_le (hq.2 a ha)⟩

/-- A primal cut in normalized coordinates. The support branch uses t = 0. -/
structure Cut (μ : Measure E) (p : Parameters) (X Y : Set E) (z z' : E) where
  convex : Convex ℝ X
  compact : IsCompact X
  positive : 0 < μ.real X
  old : z ∈ X
  new : z' ∈ Y
  F : E → ℝ
  axis : Axis X F
  t : ℝ
  offset : 0 ≤ t ∧ t ≤ p.α
  retained : Y = X ∩ {x | F x ≤ F z+t}
  left : p.β*μ.real X ≤ μ.real (X ∩ {x | F x ≤ F z})
  right : p.β*μ.real X ≤ μ.real (X ∩ {x | F z ≤ F x})

theorem Cut.change (c : Cut μ p X Y z z') (hd : finrank ℝ E = p.d)
    (hδ : 0 ≤ δ) (hq : IsCompact (directions (body X δ) A z (-1))) :
    μ.real Y ≤ (1-p.β/2)*μ.real X ∧
    μ.real (directions (body Y δ) A z' (-1)) ≤
      p.k^p.d * μ.real (directions (body X δ) A z (-1)) := by
  have h := shallowCut c.convex c.compact hd c.axis c.offset.1 c.offset.2 c.left c.right
  rw [← c.retained] at h
  have sub : Y ⊆ X := c.retained ▸ inter_subset_left
  have compact : IsCompact Y := by
    rw [c.retained]
    exact c.compact.inter_right (isClosed_le c.axis.cont continuous_const)
  have hβ := p.depth
  have hdim : (1:ℝ) ≤ p.d := by exact_mod_cast p.dim
  refine ⟨h.2,?_⟩
  rw [← hd]
  apply growthVolume p.constants.2.2.2.2 hq
  intro q hq'
  have hw := oldWidth hd c.convex c.compact compact c.new sub c.positive h.1
    ((width hδ).mp hq'.1).1
  exact growth ((le_div_iff₀ hβ).mpr (by linarith [p.half])) c.old (sub c.new) hδ hq' hw

/-- A sequence of searches with the intervening cuts and halvings.
The starting and ending sets are indices, so successive phases must match. -/
inductive Phases (μ : Measure E) (p : Parameters) :
    Set E → Set E → Set E → Set E → ℕ → ℕ → ℕ → Prop
  | last {X V : Set E} {z : E} {δ : ℝ} {A : Set E} {n : ℕ} (hx : 0 < μ.real X) (s : Search μ p X z δ V A n) :
      Phases μ p X V X (directions (body X δ) A z (-1)) 0 0 n
  | cut {X V : Set E} {z : E} {δ : ℝ} {A : Set E} {n : ℕ} {X' : Set E} {z' : E} {Y W : Set E} {J H N : ℕ} (s : Search μ p X z δ V A n)
      (hd : 0 ≤ δ) (c : Cut μ p X X' z z')
      (tail : Phases μ p X' (directions (body X' δ) A z' (-1)) Y W J H N) :
      Phases μ p X V Y W (J+1) H (n+N)
  | halve {X V : Set E} {z : E} {δ : ℝ} {A : Set E} {n : ℕ} {Y W : Set E} {J H N : ℕ} (s : Search μ p X z δ V A n)
      (hd : 0 ≤ δ)
      (tail : Phases μ p X (directions (body X (δ/2)) A z (-1)) Y W J H N) :
      Phases μ p X V Y W J (H+1) (n+N)

theorem Phases.trace (h : Phases μ p X V Y W J H N) (hd : finrank ℝ E = p.d) :
    p.Trace (μ.real X) (μ.real V) (μ.real Y) (μ.real W) J H N := by
  induction h with
  | last hx s => exact .last hx (s.block hd)
  | cut s hδ c _ ih =>
    have hq := s.compactEnd
    have h := c.change hd hδ hq
    exact .cut c.positive (s.block hd) h.1 h.2 ih
  | halve s hδ _ ih =>
    have hq := s.compactEnd
    refine .halve (s.block hd) ?_ ih
    rw [← hd]
    exact growthVolume (by norm_num) hq (fun q h => halveGrowth hδ h)
end Lemmata.LogarithmicLinearOracleComplexity
