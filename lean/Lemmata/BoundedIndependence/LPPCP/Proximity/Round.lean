module

public import Lemmata.BoundedIndependence.LPPCP.Proximity.Marked
public import Lemmata.BoundedIndependence.LPPCP.Proximity.Boost

/-! Combining the high-gain verifier with the readout links. The geometric
contraction is on verifier error. Word distances accumulate additively. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open OAI.UniqueGamesTheorem.Foundations.PCP QueryIncidence Finset
namespace LPPCP.Near
variable {M D : ℕ} {S : Marked M} {F Y I : Type} [Fintype F] [Fintype Y]
  [Fintype I] [DecidableEq I]

namespace Attach
variable (U : Test F Y) (v : S.E → View I Y Bool) (hm : 0 < M)
  (hF : Fintype.card S.E ≤ Fintype.card F)

abbrev core (a : (next U v hm hF).X → Bool) : Y → Bool := fun y => a (.inl y)

lemma main_count (a : (next U v hm hF).X → Bool) :
    verifierRejectionCount U (core U v hm hF a) * (8 * scale I) ≤
      verifierRejectionCount (next U v hm hF).T a := by
  let r := rejectedEvents U (core U v hm hF a)
  let s := univ (α := Fin (8*scale I))
  have he : (r ×ˢ s).card = verifierRejectionCount U (core U v hm hF a) * (8 * scale I) := by
    rw [card_product,show s.card = _ from (card_univ.trans (Fintype.card_fin _))]; rfl
  rw [← he]
  apply count_bad (fun i => Sum.inl i : F × Fin (8*scale I) → Events M S.k I F) Sum.inl_injective
  intro i hi
  have h := (mem_filter.mp (mem_product.mp hi).1).2
  exact (ne_of_eq_of_ne h (by decide : false ≠ true))

lemma link_count [Nonempty I] (a : (next U v hm hF).X → Bool) :
    diff (fun i : Tags M S.k => (next U v hm hF).word a i.1)
      (fun i => (v (S.tag i)).get (core U v hm hF a)) ≤ verifierRejectionCount (next U v hm hF).T a := by
  apply count_blocks (fun p => Sum.inr (Sum.inl p) : Tags M S.k × Link.Tape I → Events M S.k I F)
    (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))
  intro i hi h
  exact (mem_filter.mp hi).2 (Link.sound (Y := Bits M S.k I Y) (v (S.tag i)) Sum.inl
    (.inr (.inl i.1)) (fun f => .inr (.inr (i,f))) a h)

lemma core_err (a : (next U v hm hF).X → Bool) :
    err U (core U v hm hF a) ≤ 5/4 * err (next U v hm hF).T a := by
  let R := next U v hm hF
  have hf := hm.trans_le (S.enough.trans hF)
  let : Nonempty F := Fintype.card_pos_iff.mp hf
  let : Nonempty R.E := R.nonempty hm
  have h := main_count U v hm hF a
  have h' : (verifierRejectionCount U (core U v hm hF a) : ℝ) * (8 * (scale I:ℝ)) ≤
      verifierRejectionCount R.T a := by exact_mod_cast h
  have hs : (Fintype.card R.E : ℝ) ≤ 10 * (scale I:ℝ) * Fintype.card F := by
    exact_mod_cast (limits (I := I) S hm hF).2.2
  rw [← err_mul,← err_mul R.T] at h'
  have hp := scale_pos I
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < Fintype.card F * (8 * (scale I:ℝ)))
  rw [← mul_assoc]
  exact h'.trans ((mul_le_mul_of_nonneg_left hs (err_nn R.T a)).trans_eq (by ring))

variable (hs : Fintype.card F + Fintype.card Y ≤ D * Fintype.card S.E)
include hs

lemma size : (next U v hm hF).size ≤
    (10 * scale I * D + D + 1 + Fintype.card (Link.Table I)) * S.size := by
  have he := (limits (I := I) S hm hF).2.2
  change Fintype.card (Events M S.k I F) + Fintype.card (Bits M S.k I Y) ≤ _
  rw [bit_count]
  apply le_trans _ (Nat.mul_le_mul_left _ (Nat.le_add_right (Fintype.card S.E) (Fintype.card S.X)))
  have hf : Fintype.card F ≤ D * Fintype.card S.E := by omega
  nlinarith only [he,hs,hf,S.enough,Nat.mul_le_mul_left (10 * scale I) hf,
    Nat.mul_le_mul_right (Fintype.card (Link.Table I)) S.many]

lemma drift [Nonempty I] (a : (next U v hm hF).X → Bool) (b : S.X → Bool)
    (hd : (diff (fun e => (v e).get (core U v hm hF a)) (fun e => b (S.T.query e 0)) : ℝ) ≤
      err U (core U v hm hF a) * Fintype.card S.E) :
    dist ((next U v hm hF).word a) (S.word b) / M ≤
      20 * (10 * (scale I : ℝ) * D + 2) * err (next U v hm hF).T a := by
  let R := next U v hm hF
  let : Nonempty R.E := R.nonempty hm
  let w := fun e => (v e).get (core U v hm hF a)
  let u := fun e => b (S.T.query e 0)
  have hh : diff (R.word a) (S.word b) * S.k ≤ verifierRejectionCount R.T a + diff w u := by
    rw [← Fintype.card_fin S.k,← diff_prod]
    apply le_trans (diff_tri _ (fun i => w (S.tag i)) _)
    apply Nat.add_le_add (link_count U v hm hF a)
    apply diff_le S.tag S.tag.injective
    intro i hi; unfold u; rw [S.marked]; exact hi
  have hh' : dist (R.word a) (S.word b) * S.k ≤ (verifierRejectionCount R.T a : ℝ) + diff w u := by
    rw [dist_diff]; exact_mod_cast hh
  rw [← err_mul] at hh'
  have hsize : (Fintype.card R.E : ℝ) ≤ 10 * (scale I : ℝ) * D * Fintype.card S.E := by
    have hf : Fintype.card F ≤ D * Fintype.card S.E := by omega
    have h := ((limits (I := I) S hm hF).2.2).trans (Nat.mul_le_mul_left _ hf)
    rw [← mul_assoc] at h; exact_mod_cast h
  have den : (Fintype.card S.E : ℝ) ≤ 20 * ((M:ℝ)*S.k) := by exact_mod_cast S.density
  have h₀ := err_nn R.T a
  have h₁ : err U (core U v hm hF a) ≤ 2 * err R.T a := by linarith only [core_err U v hm hF a,h₀]
  apply (div_le_iff₀ (by positivity : (0:ℝ) < M)).mpr
  have hk := S.pos
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < S.k)
  apply hh'.trans
  have h₂ := hd.trans (mul_le_mul_of_nonneg_right h₁ (by positivity))
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left hsize h₀) h₂)
  have h₃ := mul_le_mul_of_nonneg_left den
    (show 0 ≤ (10 * (scale I : ℝ) * D + 2) * err R.T a by positivity)
  linarith only [h₃]
end Attach

/-- The state invariant for iteration, independent of the graph representation. -/
structure Step (K : ℕ) (C c : ℝ) (S R : Marked M) : Prop where
  size : R.size ≤ K * S.size
  complete : ∀ a, Good S.T a → ∃ b, Good R.T b ∧ R.word b = S.word a
  sound : ∀ b, err R.T b < c → ∃ a, err S.T a ≤ (2/3) * err R.T b ∧
    dist (R.word b) (S.word a) / M ≤ C * err R.T b

theorem step : ∃ (K : ℕ) (C c : ℝ), 0 < K ∧ 0 < C ∧ 0 < c ∧
    ∀ {M : ℕ}, 0 < M → ∀ S : Marked M, ∃ R, Step K C c S R := by
  classical
  obtain ⟨I,_,_,D,c,hc,h⟩ := boost
  let K := 10 * Attach.scale I * D + D + 1 + Fintype.card (Link.Table I)
  let C := 20 * (10 * (Attach.scale I : ℝ) * D + 2)
  refine ⟨K,C,c/2,by unfold K; omega,by unfold C; positivity,by positivity,?_⟩
  intro M hm S
  let : Nonempty S.E := S.nonempty hm
  obtain ⟨F,Y,_,_,U,v,hF,hs,hcomp,hsound⟩ := h S.T
  let R := Attach.next U v hm hF
  refine ⟨R,Attach.size U v hm hF hs,?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,hb'⟩ := hcomp a ha
    exact Attach.complete U v hm hF b (S.word a) hb (fun i => by rw [hb',S.marked]; rfl)
  · intro b hb
    have hu := Attach.core_err U v hm hF b
    obtain ⟨a,ha,ha'⟩ := hsound (Attach.core U v hm hF b) (by linarith only [hu,hb,hc])
    exact ⟨a,by linarith only [ha,hu,err_nn R.T b],Attach.drift U v hm hF hs b a ha'⟩
end LPPCP.Near
