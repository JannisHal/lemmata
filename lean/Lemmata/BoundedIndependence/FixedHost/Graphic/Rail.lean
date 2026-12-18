module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Robust
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

open Paired Venue
namespace Thin
variable {J E X : Type} [DecidableEq E] {F : Frame J E X} {s : Side E → Bool}
    {q : Venue J E → Bool} (h : Thin (F.net s) q)
include h

lemma at_row (b : Bool) (j : J) (x y : Fin 5) : q (row b j x) = q (row b j y) := by
  have hi : Function.Injective (row (E := E) b j) := by intro u v e; simpa using e
  have hp := h.pull (H := pent) hi (fun _ _ he => F.ring_edge s b j he)
  exact pent_robust _ hp x y

lemma at_node (b : Bool) (i : E) (x y : Fin 8) : q (node b i x) = q (node b i y) := by
  let L : Fin 5 → Fin 8 := fun x => ⟨x.val,by omega⟩
  let R : Fin 5 → Fin 8 := fun x => ⟨x.val+3,by omega⟩
  have hl : ∀ a c, polygon a c → Town.adjacent (L a) (L c) := by unfold L; decide +kernel
  have hr : ∀ a c, polygon a c → Town.adjacent (R a) (R c) := by unfold R; decide +kernel
  have il : Function.Injective (node (J := J) b i ∘ L) := by
    intro u v e
    simpa [L,Fin.ext_iff] using e
  have ir : Function.Injective (node (J := J) b i ∘ R) := by
    intro u v e
    simpa [R,Fin.ext_iff] using e
  have al := h.pull (H := pent) il (fun _ _ he => F.inner_edge s b i (hl _ _ he))
  have ar := h.pull (H := pent) ir (fun _ _ he => F.inner_edge s b i (hr _ _ he))
  have he (z : Fin 8) : q (node b i z) = q (node b i 3) := by
    by_cases hz : z.val < 5
    · exact pent_robust _ al ⟨z.val,hz⟩ 3
    · let u : Fin 5 := ⟨z.val-3,by omega⟩
      have hh : z = R u := Fin.ext (by simp [R,u]; omega)
      rw [hh]
      exact pent_robust _ ar u 0
  exact (he x).trans (he y).symm

lemma boundary (b : Bool) (j : J) (hj : q (row b j 1) ≠ q (row b (F.R j) 1)) :
    ∃ v, (F.net s).Adj (guard b j) v ∧ q (guard b j) ≠ q v ∧
      (∃ i x, v = row b i x) := by
  by_cases hv : q (guard b j) = q (row b j 2)
  · refine ⟨_,(F.net_guard s b j _).mpr (.inr rfl),?_,_,_,rfl⟩
    exact fun he => hj ((h.at_row b j 1 2).trans (hv.symm.trans he))
  · exact ⟨_,(F.net_guard s b j _).mpr (.inl rfl),hv,_,_,rfl⟩

variable [Fintype J] (hr : Single F.R)
include hr

lemma along_rail (b : Bool) (i j : J) (x y : Fin 5) :
    q (row b i x) = q (row b j y) := by
  refine (h.at_row b i x 1).trans (Eq.trans ?_ (h.at_row b j 1 y))
  refine hr.almost (fun k => q (row b k 1)) ?_ i j
  intro u v hu hv
  obtain ⟨_,ha,ha',_,_,rfl⟩ := h.boundary b u hu
  obtain ⟨_,hb,hb',_,_,rfl⟩ := h.boundary b v hv
  have he := h ha ha' hb hb'
  rcases Sym2.eq_iff.mp he with ⟨h,_⟩|⟨h,_⟩
  · simpa using h
  · simp [Venue.guard,row] at h

lemma at_guard (b : Bool) (i j : J) (x : Fin 5) :
    q (guard b i) = q (row b j x) := by
  have ha := (F.net_guard s b i _).mpr (.inl rfl)
  have hb := (F.net_guard s b i _).mpr (.inr rfl)
  rcases h.pair ha hb (by simp [Venue.guard,row]) with he|he
  · exact he.trans (h.along_rail hr _ _ _ _ _)
  · exact he.trans (h.along_rail hr _ _ _ _ _)

end Thin

end FixedHost.Rank.Graphic
