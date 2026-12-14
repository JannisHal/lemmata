module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Union

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The combined list may use one fine step. Its price is quadratic
in the requested precision, uniformly over the whole chain. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists BranchingMoment
variable {q t : ℕ} {f : ℕ → Finset V → ℝ} {σ u : ℝ} {D J : Finset V}

def toll (q : ℕ) (u : ℝ) := 1+8*jump q u

lemma toll_nn (q : ℕ) (u : ℝ) : 0 ≤ toll q u := by unfold toll jump; positivity

lemma Chain.next_bound (h : Chain f) (p : Floors q m σ)
    (G : Finset V) (hu : 0 ≤ u) (d : ℕ) (L : ℕ → Family V)
    (P : Finset V → Prop) [DecidablePred P] (hp : ∀ D, P D → D.card ≤ 3) :
    bill (collect m fun t => L t ∪ ((L t).filter P).biUnion
      (kids G (f t) d (threshold d σ) 1 u)) (base q)
      ≤ bill (collect m L) (base q) * toll q u := by
  have hq := (base_pos p.order).le
  let A := collect m L
  let B := A.filter P
  let K := fun D => collect m fun t => kids G (f t) d (threshold d σ) 1 u D
  have hs : (collect m fun t => L t ∪ ((L t).filter P).biUnion
      (kids G (f t) d (threshold d σ) 1 u)) ⊆ A ∪ B.biUnion K := by
    intro X hx
    obtain ⟨t,ht,he⟩ := mem_collect.mp hx
    rcases mem_union.mp he with hl | hl
    · exact mem_union_left _ (into_collect L ht hl)
    obtain ⟨D,hd,hh⟩ := mem_biUnion.mp hl
    obtain ⟨hm,hp⟩ := mem_filter.mp hd
    exact mem_union_right _ (mem_biUnion.mpr
      ⟨D,mem_filter.mpr ⟨into_collect L ht hm,hp⟩,mem_collect.mpr ⟨t,ht,hh⟩⟩)
  have he := (bill_bi B K hq).trans
    (sum_le_sum (fun D hd => h.kids_bound p G (hp D (mem_filter.mp hd).2) hu d))
  rw [← sum_mul] at he
  refine (bill_mono hq hs).trans ((bill_union _ _ hq).trans ?_)
  rw [toll,mul_add,mul_one]
  exact add_le_add le_rfl (he.trans (mul_le_mul_of_nonneg_right
    (bill_mono hq (filter_subset _ _)) (by unfold jump; positivity)))

lemma Chain.grow_bound (h : Chain f) (p : Floors q m σ)
    (G : Finset V) (d : ℕ) (L : ℕ → Family V) {b : ℕ} (hb : b ≤ 2) :
    bill (collect m fun t => grow G (f t) d (threshold d σ) 1 1 b (L t)) (base q)
      ≤ bill (collect m L) (base q) * toll q 1 :=
  h.next_bound p G zero_le_one d L (fun D => D.card = b) fun _ hd =>
    hd.le.trans (hb.trans (by decide))

def high (G : Finset V) (f : ℕ → Finset V → ℝ) (m d : ℕ) (σ u : ℝ) :=
  collect m fun t => extra G (f t) d (threshold d σ) 1 u

def highPrice (q : ℕ) (u : ℝ) := (toll q 1)^3 * toll q u

lemma highPrice_nn (q : ℕ) (u : ℝ) : 0 ≤ highPrice q u :=
  mul_nonneg (pow_nonneg (toll_nn _ _) _) (toll_nn _ _)

theorem Chain.high_bill (h : Chain f) (p : Floors q m σ)
    (G : Finset V) (d : ℕ) (hu : 0 ≤ u) :
    bill (high G f m d σ u) (base q) ≤ highPrice q u := by
  let A := fun _ : ℕ => ({∅} : Family V)
  let B := fun t => grow G (f t) d (threshold d σ) 1 1 0 (A t)
  let C := fun t => early G (f t) d (threshold d σ) 1 1
  let L := fun t => strong G (f t) d (threshold d σ)
  have he : collect m A = ({∅} : Family V) := by
    ext X
    rw [mem_collect]
    simp [A]
    exact fun _ => ⟨_,le_rfl⟩
  have ha : bill (collect m B) (base q) ≤ toll q 1 := by
    have he₀ := h.grow_bound p G d A (show 0 ≤ 2 by decide)
    simpa only [he,bill,sum_singleton,card_empty,pow_zero,one_mul] using he₀
  have hb : bill (collect m C) (base q) ≤ (toll q 1)^2 := by
    rw [sq]
    exact (h.grow_bound p G d B (show 1 ≤ 2 by decide)).trans
      (mul_le_mul_of_nonneg_right ha (toll_nn _ _))
  have hc : bill (collect m L) (base q) ≤ (toll q 1)^3 := by
    have he₂ := h.grow_bound p G d C (show 2 ≤ 2 by decide)
    rw [pow_succ]
    simp only [L,strong,listed,one_pow]
    exact he₂.trans (mul_le_mul_of_nonneg_right hb (toll_nn _ _))
  have he₃ := h.next_bound p G hu d L (fun D => D.card ≤ 3) fun _ hd => hd
  simp only [high,extra,div_one]
  exact he₃.trans (mul_le_mul_of_nonneg_right hc (toll_nn _ _))

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
