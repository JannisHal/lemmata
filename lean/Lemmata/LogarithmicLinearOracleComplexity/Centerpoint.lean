module
public import Lemmata.LogarithmicLinearOracleComplexity.PDL
public import Mathlib.Analysis.Convex.Radon

/-! A self-contained choice of depth via Helly's theorem. For a dimension-
independent depth the paper uses the stronger Grünbaum inequality. -/
@[expose] public section
noncomputable section
open Set MeasureTheory Module Real
open scoped RealInnerProductSpace
namespace Lemmata.LogarithmicLinearOracleComplexity.PDL
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {p : Parameters}

theorem centersOfHelly (hd : finrank ℝ E = p.d) (hb : p.β ≤ 1/((p.d:ℝ)+1)) :
    Centers μ p := by
  classical
  intro X hx
  let m := p.β*μ.real X
  have hp := hx.pos
  have hm : 0 < m := mul_pos p.depth hp
  have hm' : m < μ.real X := mul_lt_of_lt_one_left hp (by linarith [p.half])
  let J := {Y : Set E // IsCompact Y ∧ Convex ℝ Y ∧ μ.real (X \ Y) < m}
  have meet (s : Finset J) (hs : s.card ≤ finrank ℝ E + 1) :
      (⋂ i ∈ s, (i : Set E)).Nonempty := by
    rcases s.eq_empty_or_nonempty with h|h
    · simp [h]
    by_contra hn
    have eq : (⋃ i ∈ s, X \ (i : Set E)) = X := by
      ext x
      simp only [mem_iUnion,mem_sdiff]
      constructor
      · rintro ⟨_,_,h,_⟩; exact h
      · intro xx
        by_contra! h'
        exact hn ⟨x,mem_iInter₂.mpr (fun i hi => h' i hi xx)⟩
    have hlt := (measureReal_biUnion_finset_le (μ := μ) s (fun i => X \ (i : Set E))).trans_lt
      (Finset.sum_lt_sum_of_nonempty (g := fun _ => m) h fun i _ => i.property.2.2)
    rw [eq,Finset.sum_const,nsmul_eq_mul] at hlt
    rw [hd] at hs
    have hc : (s.card:ℝ) ≤ p.d + (1:ℝ) := by exact_mod_cast hs
    have hle : (s.card:ℝ)*p.β ≤ 1 := by
      have := (le_div_iff₀ (by positivity)).mp hb
      nlinarith [p.depth]
    unfold m at hlt
    linarith [mul_le_mul_of_nonneg_right hle hp.le]
  obtain ⟨z,hz⟩ := Convex.helly_theorem_compact' (F := fun i : J => i.val)
    (fun i => i.property.2.1) (fun i => i.property.1) meet
  have all := mem_iInter.mp hz
  have left (u : E) : m ≤ μ.real (X ∩ {y | ⟪u,y⟫ ≤ ⟪u,z⟫}) := by
    by_contra! he
    have hk : IsCompact (X ∩ {y | ⟪u,y⟫ ≤ ⟪u,z⟫}) :=
      hx.compact.inter_right (isClosed_le (by fun_prop) continuous_const)
    obtain ⟨U,sub,ho,small⟩ := hk.exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal m)
      ((ENNReal.lt_ofReal_iff_toReal_lt hk.measure_lt_top.ne).mpr he)
    have hU := small.ne_top
    have hsmall : μ.real U < m := (ENNReal.lt_ofReal_iff_toReal_lt hU).mp small
    have ne : (X ∩ Uᶜ).Nonempty := by
      by_contra! h
      have hsub : X ⊆ U := fun x h₁ => by
        by_contra hh
        have : x ∈ X ∩ Uᶜ := ⟨h₁,hh⟩
        rw [h] at this
        exact this
      exact hm'.not_ge ((measureReal_mono hsub hU).trans hsmall.le)
    obtain ⟨v,hv,hl⟩ := (hx.compact.inter_right ho.isClosed_compl).exists_isMinOn ne
      (show Continuous (fun y => ⟪u,y⟫) by fun_prop).continuousOn
    let Y := X ∩ {y | ⟪u,v⟫ ≤ ⟪u,y⟫}
    have ky : IsCompact Y := hx.compact.inter_right (isClosed_le continuous_const (by fun_prop))
    have cy : Convex ℝ Y := hx.convex.inter (convex_halfSpace_ge
      (f := fun y => ⟪u,y⟫) ⟨by intros; exact inner_add_right _ _ _,
        by intros; exact real_inner_smul_right _ _ _⟩ _)
    have hy : X \ Y ⊆ U := by
      intro y h
      by_contra h'
      exact h.2 ⟨h.1,hl (show y ∈ X ∩ Uᶜ from ⟨h.1,h'⟩)⟩
    have hyz : z ∈ Y := all ⟨Y,ky,cy,(measureReal_mono hy hU).trans_lt hsmall⟩
    exact hv.2 (sub ⟨hv.1,hyz.2⟩)
  refine ⟨z,all ⟨X,hx.compact,hx.convex,by simpa using hm⟩,left,?_⟩
  intro u
  simpa only [inner_neg_left,neg_le_neg_iff] using left (-u)
end Lemmata.LogarithmicLinearOracleComplexity.PDL
