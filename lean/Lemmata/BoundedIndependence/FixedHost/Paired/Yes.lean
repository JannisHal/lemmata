module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Routes
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-! Achievable inputs have a tour with few expensive edges.
The coefficient of the switch count is controlled by the girth. -/

namespace Town
variable {E : Type} [DecidableEq E] [Fintype E] {p : ℕ}

omit [DecidableEq E] in
lemma total (p : ℕ) : Fintype.card (Town E p) = 8*Fintype.card E + p := by
  simp [Town,mul_comm]

lemma spare_card (p : ℕ) : ((univ : Finset E).biUnion (block p))ᶜ.card = p := by
  have hd : (↑(univ : Finset E) : Set E).PairwiseDisjoint (block p) :=
    fun _ _ _ _ h => apart h
  rw [card_compl,card_biUnion hd,total]
  simp [block,mul_comm]

lemma not_all (hp : 0 < p) : (univ : Finset E).biUnion (block p) ≠ univ := by
  intro h
  have he := spare_card (E := E) p
  rw [h] at he
  simp at he
  omega

end Town

namespace Plan
open Town
variable {J E X H : Type} [DecidableEq E] [Fintype E] (P : Plan J E X)
  [Group H] {p g : ℕ} {A : Alphabet H g}
  {b : Cube J} {w : Cube E} {s : Side E → Bool}

theorem cheap_input (hp : 0 < p) (hX : 3 ≤ Fintype.card (Town E p))
    (L : P.Lift A) (hs : P.Signals b s) (hw : P.RealizesInput b w) :
    ∃ (C : Circuit (Town E p)) (n : ℕ),
      g*n ≤ 2*Fintype.card E + g*(2*P.O.heads.card) ∧
      C.twiceCost (P.price p s) ≤ 2*(Fintype.card (Town E p) + n + p) := by
  have hc := (P.project hs hw L).charge P.O.ends (P.loose hs hw)
  obtain ⟨C,n,hn,hC⟩ := (P.realization p hs hw).realize hc hX (not_all hp)
  refine ⟨C,n,?_,?_⟩
  · rw [sum_add_distrib,sum_const,card_univ,smul_eq_mul,← mul_sum,
      P.O.end_count,mul_comm (Fintype.card E)] at hn
    exact hn
  · change C.twiceCost (P.price p s) ≤
      2*(Fintype.card (Town E p) + n + ((univ : Finset E).biUnion (block p))ᶜ.card) at hC
    rwa [spare_card] at hC

end Plan

end FixedHost.Rank.Paired
