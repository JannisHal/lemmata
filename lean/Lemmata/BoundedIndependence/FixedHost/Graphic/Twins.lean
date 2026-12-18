module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Rail
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

open Paired Venue

/-!
Two public ports attach every switch to its rail. At least
two private ports cross between copies. None of these links
can alone disconnect the net.
-/
variable {J E X : Type}

lemma two_loose [Fintype E] [Nonempty E] (O : Order E) :
    ∃ a d, a ≠ d ∧ Loose O a ∧ Loose O d := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ O.depth univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ O.depth univ_nonempty
  have he : O.prev i = i := by
    by_contra hn
    exact (O.earlier i hn).not_ge (hi _ (mem_univ _))
  refine ⟨(i,false),(j,true),by simp,?_,?_⟩
  · intro a h
    rcases h with h|h
    · cases h.1
    · exact h.2.2.2 (h.2.2.1.symm.trans he)
  · intro a h
    rcases h with h|h
    · have h₁ : O.prev a.1 = j := h.2.2.1
      have h₂ : j ≠ a.1 := h.2.2.2
      have h₃ := O.earlier a.1 (h₁.symm ▸ h₂)
      rw [h₁] at h₃
      exact h₃.not_ge (hj _ (mem_univ _))
    · cases h.2.1

variable [DecidableEq E] {F : Frame J E X} {s : Side E → Bool}

lemma Frame.twin {a : Side E} (h : Loose F.P.O a) :
    (F.net s).Adj (pin false a (s a)) (pin true a (s a)) := by
  have he := F.net_peer s false a
  simpa only [Frame.peer,mate_loose _ h,Bool.not_false] using he

namespace Thin
variable {q : Venue J E → Bool} (h : Thin (F.net s) q) [Fintype J] (hr : Single F.R)
include h hr

lemma attached (b : Bool) (i : E) (x : Fin 8) (j : J) :
    q (node b i x) = q (row b j 1) := by
  have ha := F.net_contact s b (i,false)
  have hb := F.net_contact s b (i,true)
  have hu := h.pair ha hb (by
    rw [ne_eq,Sym2.eq_iff,pin_eq]
    simp [Frame.contact,pin,node,row])
  have he (t : Bool) (hh : q (pin b (i,t) (!s (i,t))) = q (F.contact b (i,t))) :
      q (node b i x) = q (row b j 1) :=
    (h.at_node b i x _).trans (hh.trans (h.along_rail hr b _ j _ 1))
  exact hu.elim (he false) (he true)

lemma one_copy (u : Venue J E) (j : J) : q u = q (row u.1 j 1) := by
  obtain ⟨b,⟨i,x⟩|⟨k,y⟩|k⟩ := u
  · exact h.attached hr b i x j
  · exact h.along_rail hr b k j y 1
  · exact h.at_guard hr b k j 1

lemma both [Fintype E] [Nonempty E] (j : J) :
    q (row false j 1) = q (row true j 1) := by
  obtain ⟨a,d,hn,ha,hd⟩ := two_loose F.P.O
  have hu := h.pair (Frame.twin ha) (Frame.twin hd) (by simp [pin_eq,hn])
  have he (c : Side E) (hh : q (pin false c (s c)) = q (pin true c (s c))) :
      q (row false j 1) = q (row true j 1) :=
    (h.one_copy hr (pin false c (s c)) j).symm.trans
      (hh.trans (h.one_copy hr (pin true c (s c)) j))
  exact hu.elim (he a) (he d)

end Thin

theorem Frame.robust [Fintype J] [Fintype E] [Nonempty E] (F : Frame J E X)
    (s : Side E → Bool) (hr : Single F.R) : Robust (F.net s) := by
  intro q h u v
  obtain ⟨i⟩ := (inferInstance : Nonempty E)
  let j := F.P.row (i,false)
  rw [h.one_copy hr u j,h.one_copy hr v j]
  cases u.1 <;> cases v.1 <;> simp [h.both hr j]

end FixedHost.Rank.Graphic
