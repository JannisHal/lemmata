module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Passages
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-! Each consecutive pair of switches has a wire from its right
side to the next left side. Charge one end for each missing neighbor. -/

namespace Order
variable {E : Type} [DecidableEq E] [Fintype E] (O : Order E)

def forward (a b : Side E) : Prop :=
  a.2 = true ∧ b.2 = false ∧ O.prev b.1 = a.1 ∧ a.1 ≠ b.1

def wire (a b : Side E) := O.forward a b ∨ O.forward b a

omit [DecidableEq E] [Fintype E] in
lemma symm {a b : Side E} (h : O.wire a b) : O.wire b a := h.symm

omit [DecidableEq E] [Fintype E] in
lemma wire_ne {a b : Side E} (h : O.wire a b) : a.1 ≠ b.1 := by
  rcases h with h|h
  · exact h.2.2.2
  · exact h.2.2.2.symm

omit [DecidableEq E] [Fintype E] in
lemma unique_wire {a b c : Side E} (h : O.wire a b) (h' : O.wire a c) :
    b = c := by
  rcases h with ⟨ha,hb,hb',hn⟩|⟨hb,ha,hb',hn⟩ <;>
    rcases h' with ⟨ha',hc,hc',hn'⟩|⟨hc,ha',hc',hn'⟩
  · exact Prod.ext (O.unique _ _ (hb'.symm ▸ hn) (hc'.symm ▸ hn')
      (hb'.trans hc'.symm)) (hb.trans hc.symm)
  · simp_all
  · simp_all
  · exact Prod.ext (hb'.symm.trans hc') (hb.trans hc.symm)

omit [DecidableEq E] [Fintype E] in
lemma consecutive {i : E} (h : O.prev i ≠ i) : O.wire (O.prev i,true) (i,false) :=
  .inl ⟨rfl,rfl,rfl,h⟩

def ends (i : E) := (if O.prev i = i then 1 else 0) + (1 - (O.later i).card)

lemma loose (a : Side E) (h : ∀ b, ¬O.wire a b) : 1 ≤ O.ends a.1 := by
  obtain ⟨i,u⟩ := a
  change 1 ≤ O.ends i
  cases u
  · by_cases hi : O.prev i = i
    · simp [ends,hi]
    exact (h _ (O.symm (O.consecutive hi))).elim
  · have hl : O.later i = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro j hj
      obtain ⟨hn,rfl⟩ := (O.mem_later _ _).mp hj
      exact h _ (O.consecutive hn)
    simp [ends,hl]

lemma end_count : (∑ i, O.ends i) = 2*O.heads.card := by
  have he : (∑ i, (O.later i).card) = (univ.filter (fun j => O.prev j ≠ j)).card := by
    have hh (i : E) : O.later i = (univ.filter (fun j => O.prev j ≠ j)).filter
        (fun j => O.prev j = i) := by ext; simp
    simp only [hh]
    rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr (by simp)]
  have hh : ∑ i, (if O.prev i = i then 1 else 0) = O.heads.card := by
    rw [← card_filter]; rfl
  simp only [ends,sum_add_distrib,hh]
  rw [sum_tsub_distrib _ (fun i _ => O.one_later i),he,sum_const,card_univ,smul_eq_mul,mul_one]
  have hc := card_filter_add_card_filter_not (s := univ) (fun j => O.prev j = j)
  rw [card_univ] at hc
  simp only [heads,ne_eq] at hc ⊢
  omega

end Order

end FixedHost.Rank.Paired
