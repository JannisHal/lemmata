module
public import Lemmata.LogarithmicLinearOracleComplexity.Certificate
public import Mathlib.Analysis.Convex.Join

/-! Existence of the two optimization witnesses used by the feasible method. -/
@[expose] public section
noncomputable section
open scoped RealInnerProductSpace Pointwise
open Set
namespace Lemmata.LogarithmicLinearOracleComplexity
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C X A : Set E} {f : E → ℝ} {D G δ α : ℝ}

theorem compactBody [FiniteDimensional ℝ E] (hk : IsCompact X) (hc : Convex ℝ X)
    (hne : X.Nonempty) (hd : 0 ≤ δ) : IsCompact (body X δ) := by
  let B := Metric.closedBall (0:E) δ
  have hb : (0:E) ∈ B := Metric.mem_closedBall_self hd
  have hdiff : IsCompact (X-X) := by
    have eq : X-X = (fun t : E × E => t.1 - t.2) '' (X ×ˢ X) := by
      ext x
      rw [mem_sub]
      exact ⟨fun ⟨a,ha,b,hb,h⟩ => ⟨(a,b),⟨ha,hb⟩,h⟩,
        fun ⟨t,ht,h⟩ => ⟨t.1,ht.1,t.2,ht.2,h⟩⟩
    rw [eq]
    exact (hk.prod hk).image (by fun_prop)
  have he : body X δ = convexJoin ℝ (X-X) B := by
    have heq : {v | ∃ x ∈ X, ∃ y ∈ X, v = x-y} = X-X := by
      ext x
      simp only [mem_ofPred,mem_sub,eq_comm]
    have hball : {v : E | ‖v‖ ≤ δ} = B := by ext; simp [B,Metric.mem_closedBall]
    rw [body, heq, hball]
    exact (hc.sub hc).convexHull_union (convex_closedBall _ _) (hne.sub hne) ⟨_,hb⟩
  let F := fun t : (E × E) × ℝ => (1-t.2) • t.1.1 + t.2 • t.1.2
  have eq : convexJoin ℝ (X-X) B = F '' (((X-X) ×ˢ B) ×ˢ Icc (0:ℝ) 1) := by
    ext x
    simp only [mem_convexJoin, segment_eq_image]
    exact ⟨fun ⟨a,ha,b,hb,t,ht,h⟩ => ⟨((a,b),t),⟨⟨ha,hb⟩,ht⟩,h⟩,
      fun ⟨t,ht,h⟩ => ⟨_,ht.1.1,_,ht.1.2,_,ht.2,h⟩⟩
  rw [he,eq]
  exact ((hdiff.prod (isCompact_closedBall _ _)).prod isCompact_Icc).image
    (by unfold F; fun_prop)

theorem witnesses [FiniteDimensional ℝ E] (hk : IsCompact X) (hc : Convex ℝ X)
    (hne : X.Nonempty) (hd : 0 ≤ δ) (hA : A.Finite) (ha : 0 < α) (z : E) :
    (∃ x ∈ convexHull ℝ A, ∃ v ∈ body X δ, x = z + α • v) ∨
    (directions (body X δ) A z α).Nonempty :=
  archiveAlternative hA (compactBody hk hc hne hd) (convex_convexHull ℝ _)
    (subset_convexHull ℝ _ (.inr (by simpa using hd : ‖(0:E)‖ ≤ δ))) ha z

theorem History.existsSolution {h : History E} (v : h.Valid C f D G)
    (hk : IsCompact h.box) (he : h.eval.Finite) : ∃ x y t, h.Solution f x y t := by
  classical
  have ho : IsCompact h.outer := by
    have eq : h.outer = h.box ∩ ⋂ ps ∈ h.lmo, {y | 0 ≤ ⟪ps.1,y-ps.2⟫} := by
      ext x
      simp [History.outer]
    rw [eq]
    exact hk.inter_right (isClosed_biInter fun ps _ =>
      isClosed_le continuous_const (by fun_prop))
  have h₀ : h.x₀ ∈ C := (v.fo _ v.init).1
  have hn : h.outer.Nonempty := by
    refine ⟨h.x₀,v.box_mem h₀,?_⟩
    intro ps hp
    rw [inner_sub_right]
    exact sub_nonneg.mpr ((v.lmo ps hp).2 _ h₀)
  have ne : he.toFinset.Nonempty := ⟨_,he.mem_toFinset.mpr v.init⟩
  let L := fun (xg : E × E) (y : E) => f xg.1 + ⟪xg.2,y-xg.1⟫
  let F := fun y => he.toFinset.sup' ne (fun xg => L xg y)
  have hf : Continuous F := Continuous.finset_sup'_apply (f := L) ne
    (fun xg _ => by unfold L; fun_prop)
  obtain ⟨y,hy,hmin⟩ := ho.exists_isMinOn hn hf.continuousOn
  obtain ⟨a,ha,hle⟩ := Finset.exists_min_image _ (fun xg => f xg.1) ne
  refine ⟨a.1,y,F y,⟨a.2,he.mem_toFinset.mp ha⟩,
    fun xg hx => hle xg (he.mem_toFinset.mpr hx), ⟨hy,?_⟩,?_⟩
  · intro xg hx
    exact Finset.le_sup' (fun t => L t y) (he.mem_toFinset.mpr hx)
  · intro z t ht
    exact (hmin ht.1).trans (Finset.sup'_le ne _ fun xg hx =>
      ht.2 xg (he.mem_toFinset.mp hx))
end Lemmata.LogarithmicLinearOracleComplexity
