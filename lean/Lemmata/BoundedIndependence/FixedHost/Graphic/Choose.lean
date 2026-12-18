module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Pass
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

open Paired Venue
namespace Frame
variable {J E X : Type} [DecidableEq E] (F : Frame J E X)
    (s : Side E → Bool) (K : Pattern J E)

/-!
Choose the edges of a factor. Each terminal is used exactly when
its physical index is the switch mode. On a private wire this
decision agrees at the two ends.
-/
variable (w : Cube E)

def reports (j : J) : Cube Color := fun c => Plan.Reports w s (F.P.atRow j c)

def choose : Pattern J E where
  inner i := Pass.keep (w i)
  ring j := Pentagon.keep (F.reports s w j)
  use i k := decide (k = w i)

omit [DecidableEq E] in
lemma report_iff (a : Side E) :
    decide ((!s a) = w a.1) = Plan.Reports w s a := by
  simp only [Plan.Reports]
  cases s a <;> cases w a.1 <;> decide

lemma active (j : J) (x : Fin 5) :
    F.exitAt s (F.choose s w) j x = Pentagon.active (F.reports s w j) x := by
  simp only [exitAt,choose,Pentagon.active,reports,report_iff]

variable {F s w} {t : Cube J} (hs : F.P.Signals t s) (hw : F.P.RealizesInput t w)

include hs hw in
lemma ok : F.Consistent s (F.choose s w) where
  inner i := Pass.comm (w i)
  ring j := Pentagon.comm (F.reports s w j)
  inner_zero i := Pass.zero (w i)
  ring_zero j := Pentagon.zero (F.reports s w j)
  wire a d h := by
    have hh := F.P.agrees hs hw h
    have he (c : Side E) : (F.choose s w).use c.1 (s c) = !Plan.Reports w s c := by
      simp only [choose,Plan.Reports]
      cases s c <;> cases w c.1 <;> decide
    rw [he,he,hh]

def selected (hs : F.P.Signals t s) (hw : F.P.RealizesInput t w) : SimpleGraph (Venue J E) :=
  graph (ok hs hw)

include hs hw

lemma selected_sub : selected hs hw ≤ F.net s := by
  intro u v ha
  obtain ⟨b,⟨i,x⟩|⟨j,y⟩|j⟩ := u
  · rw [show (b,Sum.inl (i,x)) = node (J := J) b i x from rfl,net_node]
    rcases (F.move_node _ _ b i x v).mp ha with ⟨z,hz,rfl⟩|⟨hx,_,rfl⟩
    · exact .inl ⟨_,Pass.sub hz,rfl⟩
    · exact .inr ⟨hx,rfl⟩
  · rw [show (b,Sum.inr (Sum.inl (j,y))) = row (E := E) b j y from rfl,net_row]
    rcases (F.move_row _ _ b j y v).mp ha with ⟨z,hz,rfl⟩|⟨_,rfl⟩
    · exact .inl ⟨_,Pentagon.sub hz,rfl⟩
    · exact .inr rfl
  · exact (F.net_guard s b j _).mpr ((F.move_guard s (F.choose s w) b j v).mp ha)

lemma selected_degree (u : Venue J E) : DegreeAt (selected hs hw) u 2 := by
  obtain ⟨b,⟨i,x⟩|⟨j,y⟩|j⟩ := u
  · have hh := ((ok hs hw).node_star b i x).degree
    change DegreeAt _ _ ((univ.filter fun y => Pass.keep (w i) x y).card +
      (terminal x && decide (mode x = w i)).toNat) at hh
    rw [Pass.degree] at hh
    exact hh
  · have hh := ((ok hs hw).row_star b j y).degree
    rw [F.active] at hh
    change DegreeAt _ _ ((univ.filter fun x => Pentagon.keep (F.reports s w j) y x).card +
      (Pentagon.active (F.reports s w j) y).toNat) at hh
    rw [Pentagon.degree (F.reports s w j) (F.P.even hs hw j)] at hh
    exact hh
  · exact (ok hs hw).guard_two b j

def factor (hs : F.P.Signals t s) (hw : F.P.RealizesInput t w) : Factor (F.net s) :=
  Factor.of_graph (selected_sub hs hw) (selected_degree hs hw)

lemma factor_iff {u v : Venue J E} :
    v ∈ (factor hs hw).nb u ↔ F.Move s (F.choose s w) u v := Factor.of_graph_mem _ _

end Frame

end FixedHost.Rank.Graphic
