module

public import Lemmata.TspBounds.Binary
public import Lemmata.TspBounds.Bounds.Graph
public import Lemmata.TspBounds.Weighted.Lower

/-! Simultaneous endpoints. The finite families use the archive complexities;
the corresponding lower bounds on the full classes allow arbitrary real
variable spaces. Both conclusions use the same exponent and threshold. -/

@[expose] public noncomputable section

namespace Lemmata.TspBounds.Listed
variable {N : ℕ} {a b c : ℝ}

def On (N : ℕ) (Q : (Fin N → Fin N → ℝ) → Prop) (c a : ℝ) : Prop :=
  SizeBound (fun D : Subtype Q => D.val) c a

private lemma metric (hN : 2 ≤ N) (h : TspWeighted.General N c) (hb : b ≤ c) :
    MetricFamily N b 1.022088 (fun D => IsMetric D ∧ ∀ i j, ∃ d : ℕ, D i j = d) ∧
    On N IsMetric b 1.022088 := by
  obtain ⟨W,X,Y,hW,hX,_,hx,_,D,T,hcard,hm,hi,hl⟩ := h
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let M := fun i u v => D i (e u) (e v)
  have promise (i) : IsMetric (M i) := by
    refine ⟨?_,?_,fun u v => (hm i).symm _ _,fun u v w => (hm i).triangle _ _ _⟩
    · intro u v
      by_cases h : u = v
      · subst v; exact ((hm i).self _).ge
      exact ((hm i).positive _ _ (e.injective.ne h)).le
    · intro u v
      constructor
      · intro h
        by_contra hn
        exact ((hm i).positive _ _ (e.injective.ne hn)).ne' h
      · rintro rfl; exact (hm i).self _
  have low : SizeBound M c 1.022088 := of_bound e id (fun _ _ _ => rfl) hN hl
  have bound := low.weaken hb
  obtain ⟨m,hp,f,hf⟩ := enumerate bound.requires
  exact ⟨⟨m,hp,M ∘ f,fun i => ⟨promise _,fun _ _ => hi _ _ _⟩,hf⟩,
    bound.extend _ (fun i => ⟨M i,promise i⟩) (fun _ => rfl)⟩

/-- The four full classes in the arbitrary-variable-space model. -/
def AllOrders (general sparse subcubic cubic : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    On N IsMetric c general ∧ On N Sparse c sparse ∧
    GraphBound N false c subcubic ∧ (Even N → GraphBound N true c cubic)

private def Together (N : ℕ) (c : ℝ) : Prop :=
  (MetricFamily N c 1.022088 (fun D => IsMetric D ∧ ∀ i j, ∃ d : ℕ, D i j = d) ∧
    On N IsMetric c 1.022088) ∧
  (MetricFamily N c 1.008994 Sparse ∧ On N Sparse c 1.008994) ∧
  (GraphFamily N 3 false c 1.015855 ∧ GraphBound N false c 1.015855) ∧
  (Even N → GraphFamily N 3 true c 1.010570 ∧ GraphBound N true c 1.010570)

private theorem simultaneous : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, Together N c := by
  obtain ⟨a,ha,A,hA⟩ := Hamilton.subcubic
  obtain ⟨b,hb,B,hB⟩ := Hamilton.cubic
  obtain ⟨c,hc,C,hC⟩ := TspWeighted.general
  obtain ⟨d,hd,D,hD⟩ := Binary.listed
  let r := min (min a b) (min c d)
  refine ⟨r,lt_min (lt_min ha hb) (lt_min hc hd),max 2 (max (max A B) (max C D)),?_⟩
  intro N hN
  obtain ⟨ht,hn⟩ := max_le_iff.mp hN
  obtain ⟨hp,hq⟩ := max_le_iff.mp hn
  obtain ⟨hu,hv⟩ := max_le_iff.mp hp
  obtain ⟨hw,hz⟩ := max_le_iff.mp hq
  have hm := metric ht (hC N hw) (show r ≤ c from (min_le_right _ _).trans (min_le_left _ _))
  have hs := (hD N hz).weaken (show r ≤ d from (min_le_right _ _).trans (min_le_right _ _))
  have hg := graph ht (hA N hu) (show r ≤ a from (min_le_left _ _).trans (min_le_left _ _))
  rw [show (1:ℝ)+0.015855 = 1.015855 by norm_num] at hg
  refine ⟨hm,⟨binary_family hs,hs⟩,hg,fun he => ?_⟩
  have hr := graph ht (hB N hv he) (show r ≤ b from (min_le_left _ _).trans (min_le_right _ _))
  rw [show (1:ℝ)+0.010570 = 1.010570 by norm_num] at hr
  exact hr

/-- The standard visit-order formulation with an arbitrary real variable space. -/
theorem four_bounds : AllOrders 1.022088 1.008994 1.015855 1.010570 := by
  obtain ⟨c,hc,n,h⟩ := simultaneous
  refine ⟨c,hc,n,fun N hn => ?_⟩
  obtain ⟨u,v,w,z⟩ := h N hn
  exact ⟨u.2,v.2,w.2,fun e => (z e).2⟩

/-- Finite witnesses using `fcLP` and `fcSDP`, even on one host per graph class. -/
theorem finite_bounds : FiniteBounds 3 1.022088 1.008994 1.015855 1.010570 := by
  obtain ⟨c,hc,n,h⟩ := simultaneous
  refine ⟨c,hc,n,fun N hn => ?_⟩
  obtain ⟨u,v,w,z⟩ := h N hn
  exact ⟨u.1,v.1,w.1,fun e => (z (Nat.even_iff.mpr e)).1⟩

end Lemmata.TspBounds.Listed
