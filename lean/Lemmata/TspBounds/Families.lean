module

public import Lemmata.TspBounds.GraphStatement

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

theorem Requires.weaken {b : ℝ} (h : Requires D c a) (hb : b ≤ c) : Requires D b a := by
  intro α ha hα
  have hle : (⌈Real.exp (b*N)⌉₊ : ℕ∞) ≤ (⌈Real.exp (c*N)⌉₊ : ℕ∞) := by
    apply ENat.natCast_le_natCast.mpr
    exact Nat.ceil_mono (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg N)))
  exact ⟨hle.trans (h α ha hα).1,hle.trans (h α ha hα).2⟩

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

private lemma enumerate [Finite I] [Nonempty I] (h : Requires D c a) :
    ∃ n : ℕ, 0 < n ∧ ∃ e : Fin n ≃ I, Requires (D ∘ e) c a := by
  let _ := Fintype.ofFinite I
  let e := (Fintype.equivFin I).symm
  exact ⟨_,Fintype.card_pos,e,h.extend _ e.symm (fun i => by simp)⟩

/-- Enumerate the hard classes themselves. Use the same binary family as
the witness for the general integer-metric promise. -/
theorem collect (s : BinaryBound) (t : GraphicBound) :
    FiniteBounds 11 1.008994 1.008994 1.005995 1.003597 := by
  obtain ⟨b,hb,U,hu⟩ := s
  obtain ⟨g,hg,V,hv⟩ := t
  refine ⟨min b g,lt_min hb hg,max U V,?_⟩
  intro N hn
  obtain ⟨hn,hm⟩ := max_le_iff.mp hn
  have fh := sparse_finite N
  have nh := sparse_nonempty N
  obtain ⟨n,hpos,e,he⟩ := enumerate ((hu N hn).1.weaken (min_le_left b g))
  have fam (reg : Bool) (hh : reg = true → N % 2 = 0) :
      GraphFamily N 11 reg (min b g) (graphicFactor reg) := by
    obtain ⟨B,h4,hw,hf,_⟩ := hv N reg hm hh
    obtain ⟨m,hp,f,hf⟩ := enumerate (hf.weaken (min_le_right b g))
    exact ⟨B,h4,m,hp,fun i => (f i).val,fun i =>
      ⟨(f i).property.toAllowed,(f i).property.sub,fun _ _ h => (f i).property.short h⟩,hf⟩
  refine ⟨⟨n,hpos,fun i => (e i).val,fun i => ⟨(e i).property.1,?_⟩,he⟩,
    ⟨n,hpos,fun i => (e i).val,fun i => (e i).property,he⟩,?_,?_⟩
  · intro x y
    by_cases h : x = y
    · exact ⟨0,by simpa using ((e i).property.1.2.1 x y).mpr h⟩
    rcases (e i).property.2.1 x y h with h1|h2
    · exact ⟨1,by simpa using h1⟩
    · exact ⟨2,by simpa using h2⟩
  · simpa only [graphicFactor,Bool.false_eq_true,↓reduceIte] using fam false (by simp)
  · intro h
    simpa only [graphicFactor,↓reduceIte] using fam true (fun _ => h)

end Lemmata.TspBounds
