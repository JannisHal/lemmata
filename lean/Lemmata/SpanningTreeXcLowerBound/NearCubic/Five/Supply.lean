module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Prune

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Simultaneous choice of signal labels, reserve labels and stored rules. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {r : ℕ} {δ γ ρ ν : ℝ}

structure Conditions (n h r s a d K : ℕ) (δ γ ρ ν : ℝ) : Prop where
  lower : 2*s ≤ h
  upper : h ≤ 3*s
  budget : (r:ℝ)*(2*(K:ℝ)^2) ≤ ((h-2*s:ℕ):ℝ)*δ
  fixed : (r:ℝ)*h*γ < ν
  positive : 0 < δ
  blocks : 0 < d
  layer : 0 < s
  room : 2*(d*(4*a)+(4*a)) ≤ s
  gp : 0 < γ
  rp : 0 < ρ
  price : K/(d:ℝ) ≤ ρ/16
  tail : (n+1:ℝ)*(1/2)^K ≤ γ*ρ/16

structure Ready (N : Finset V) (p : Panel F W s) (a K : ℕ) (δ ρ ν : ℝ)
    (A : Fin r → Family V) (D : Fin r → Bank V) : Prop where
  limit : ∀ z ∈ F ∪ W, ∑ j, load N K (D j) z ≤ δ
  small : ∀ j, ∀ x ∈ F, x ∉ (D j).active →
    mean F (p.lift (event (omitLabel (A j) x))) ≤ ν
  valid : ∀ j, Valid (D j) N (F ∪ W) s a K ρ (A j)

theorem prepare [Fintype V] (p : Conditions N.card H.card r s a d K δ γ ρ ν)
    (hn : H ⊆ N) (A : Fin r → Family V) :
    ∃ F W, F ∪ W ⊆ H ∧ ∃ (P : Panel F W s) (D : Fin r → Bank V),
      Ready N P a K δ ρ ν A D := by
  have hsup : ∀ G ⊆ H, 2*s ≤ G.card → ∀ j : Fin r, ∀ z ∈ G,
      γ ≤ density G s (omitLabel (A j) z) →
      ∃ D, Stored N G s a K ρ (omitLabel (A j) z) D := by
    intro G hg hc j z _ hm
    have hr := p.room
    have hc' : RepairParams N G s (4*a) d K γ ρ :=
      ⟨hg.trans hn,p.blocks,p.layer,by omega,by omega,p.gp,p.rp,p.price,p.tail⟩
    obtain ⟨D,hd,he⟩ := repair hc' hm
    refine ⟨D,hd,G,Subset.refl _,(card_le_card hg).trans p.upper,he.trans ?_⟩
    linarith [p.rp]
  obtain ⟨D,hw,hg,hs⟩ := prune p.positive p.lower p.budget hsup
  have hc : pool N H K δ D ⊆ H := filter_subset _ _
  have hn' : (r:ℝ)*(pool N H K δ D).card*γ < ν := by
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (card_le_card hc)) (by positivity)) p.gp.le) p.fixed
  obtain ⟨F,W,hF,P,hh⟩ := choose_panel hg p.gp.le hn' hs
  exact ⟨F,W,hF.trans hc,P,D,fun z hz => (mem_filter.mp (hF hz)).2,hh,
    fun j => (hw j).shrink hF⟩

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
