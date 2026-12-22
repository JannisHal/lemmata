module

public import Lemmata.TspBounds.GraphStatement
public import Lemmata.TspBounds.Bounds.Standard

/-! Simultaneous finite witnesses. Reindexing the objectives need not change
any point, equation, inequality or coefficient of the common pencil. -/

@[expose] public noncomputable section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence.FixedHost.Rank.Graphic

variable {N : ℕ} {I J : Type} {D : I → Fin N → Fin N → ℝ} {a c : ℝ}

/-- The subfamily's embedding need not be injective. Instance labels may repeat. -/
theorem Requires.extend (E : J → Fin N → Fin N → ℝ) (f : I → J)
    (eq : ∀ i, E (f i) = D i) (h : Requires D c a) : Requires E c a := by
  have hd : D = E ∘ f := funext fun i => (eq i).symm
  subst D
  intro α ha hb
  obtain ⟨hl,hs⟩ := h α ha hb
  constructor
  · refine le_iInf₂ fun r ⟨d,L,s,p,w,hp,hw⟩ => hl.trans ?_
    exact iInf₂_le r ⟨d,L,s,p,w ∘ f,hp,fun i hi => hw (f i) hi⟩
  · refine le_iInf₂ fun r ⟨d,L,G,p,w,hp,hw⟩ => hs.trans ?_
    exact iInf₂_le r ⟨d,L,G,p,w ∘ f,hp,fun i hi => hw (f i) hi⟩

namespace Listed

/-- The extension also works before restricting to finite-dimensional variables. -/
theorem SizeBound.extend (E : J → Fin N → Fin N → ℝ) (f : I → J)
    (eq : ∀ i, E (f i) = D i) (h : SizeBound D c a) : SizeBound E c a := by
  have hd : D = E ∘ f := funext fun i => (eq i).symm
  subst D
  intro α ha hb
  dsimp only
  intro r V _ _ L
  obtain ⟨hl,hs⟩ := h α ha hb r V L
  exact ⟨fun s p w ⟨hp,hw⟩ => hl s p (w ∘ f) ⟨hp,fun i hi => hw (f i) hi⟩,
    fun G p w ⟨hp,hw⟩ => hs G p (w ∘ f) ⟨hp,fun i hi => hw (f i) hi⟩⟩

theorem SizeBound.weaken {b : ℝ} (h : SizeBound D c a) (hb : b ≤ c) : SizeBound D b a := by
  intro α ha hα
  dsimp only
  intro r V _ _ L
  have le := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg N))
  obtain ⟨hl,hs⟩ := h α ha hα r V L
  exact ⟨fun s p w hf => le.trans (hl s p w hf),fun G p w hf => le.trans (hs G p w hf)⟩

private lemma sparse_finite (N : ℕ) : Finite {D : Fin N → Fin N → ℝ // Sparse D} := by
  classical
  apply Finite.of_injective (fun D : {D : Fin N → Fin N → ℝ // Sparse D} =>
    fun i j => decide (D.val i j = 1))
  intro D E he
  apply Subtype.ext
  funext i j
  by_cases hij : i = j
  · exact ((D.property.1.2.1 i j).mpr hij).trans ((E.property.1.2.1 i j).mpr hij).symm
  have h := congrFun (congrFun he i) j
  have iff : D.val i j = 1 ↔ E.val i j = 1 := decide_eq_decide.mp h
  by_cases hd : D.val i j = 1
  · exact hd.trans (iff.mp hd).symm
  exact ((D.property.2.1 i j hij).resolve_left hd).trans
    ((E.property.2.1 i j hij).resolve_left (mt iff.mpr hd)).symm

private lemma sparse_nonempty (N : ℕ) : Nonempty {D : Fin N → Fin N → ℝ // Sparse D} := by
  classical
  refine ⟨⟨fun i j => if i = j then 0 else 2, ⟨?_,?_,?_,?_⟩,?_,?_⟩⟩
  · intro i j; dsimp; split <;> norm_num
  · intro i j; dsimp; split <;> simp_all
  · intro i j; simp [eq_comm]
  · intro i j k; dsimp; split_ifs <;> norm_num; grind
  · intro i j h; simp [h]
  · intro i
    have no (j : Fin N) : (if i = j then (0:ℝ) else 2) ≠ 1 := by split <;> norm_num
    simp [no]

lemma enumerate [Finite I] [Nonempty I] (h : Requires D c a) :
    ∃ n : ℕ, 0 < n ∧ ∃ e : Fin n ≃ I, Requires (D ∘ e) c a := by
  let _ := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  exact ⟨_,Fintype.card_pos,e,h.extend _ e.symm (fun i => by simp)⟩

/-- An upper bound on the number of unit neighbors is enough; no
regularity of the unit-distance graph is needed. -/
lemma binary_family (h : SizeBound (fun D : {D : Fin N → Fin N → ℝ // Sparse D} => D.val) c a) :
    MetricFamily N c a Sparse := by
  have := sparse_finite N
  have := sparse_nonempty N
  obtain ⟨n,hpos,e,he⟩ := enumerate h.requires
  exact ⟨n,hpos,fun i => (e i).val,fun i => (e i).property,he⟩

end Listed

end Lemmata.TspBounds
