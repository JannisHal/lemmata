module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Plan
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-! The matching chosen at an achievable input. -/

namespace Plan
variable {J E X H : Type} [DecidableEq E] (P : Plan J E X)

lemma triple_even : ∀ f : Color → Bool, parity univ f = false → ∀ i, f i = true →
    ∃ j, j ≠ i ∧ f j = true ∧ ∀ k, k ≠ i → f k = true → k = j := by
  decide +kernel

variable {b : Cube J} {w : Cube E} {s : Side E → Bool}

def paired (w : Cube E) (s : Side E → Bool) (a c : Side E) : Prop :=
  (Reports w s a = true ∧ Reports w s c = true ∧ P.row a = P.row c ∧ a ≠ c) ∨
  (Reports w s a = false ∧ Reports w s c = false ∧ P.O.wire a c)

lemma partner (hs : P.Signals b s) (hw : P.RealizesInput b w)
    (a : Side E) (ha : Reports w s a = true) :
    ∃ c, P.paired w s a c ∧ ∀ d, P.paired w s a d → d = c := by
  let j := P.row a
  let f := fun i => Reports w s (P.atRow j i)
  have he : f (P.color a.1) = true := by simpa [f,j]
  obtain ⟨i,hi,hu,hk⟩ := triple_even f (P.even hs hw j) (P.color a.1) he
  refine ⟨P.atRow j i,.inl ⟨ha,hu,(P.row_at j i).symm,?_⟩,?_⟩
  · intro hn
    exact hi ((P.color_at j i).symm.trans (congrArg (fun q : Side E => P.color q.1) hn.symm))
  intro d hd
  rcases hd with ⟨_,hr,hr',hne⟩|⟨hf,_⟩
  · have hd' : P.atRow j (P.color d.1) = d := by rw [show j = P.row d from hr',P.at_row]
    have hi' : P.color d.1 ≠ P.color a.1 := fun h =>
      hne (P.eq_of_row hr' h.symm)
    have hfd : f (P.color d.1) = true := by unfold f; rw [hd',hr]
    rw [← hk _ hi' hfd,hd']
  · simp [ha] at hf

def matching (hs : P.Signals b s) (hw : P.RealizesInput b w) : Matching E where
  join := P.paired w s
  symm := by
    rintro a c (⟨ha,hc,he,hn⟩|⟨ha,hc,hl⟩)
    · exact .inl ⟨hc,ha,he.symm,hn.symm⟩
    · exact .inr ⟨hc,ha,P.O.symm hl⟩
  irr := by
    rintro a (⟨_,_,_,hn⟩|⟨_,_,hl⟩)
    · exact hn rfl
    · exact P.O.wire_ne hl rfl
  unique := by
    intro a c d hc hd
    cases ha : Reports w s a
    · have h' {i} (h : P.paired w s a i) : P.O.wire a i := by
        rcases h with ⟨hf,_⟩|⟨_,_,hf⟩
        · simp [ha] at hf
        · exact hf
      exact P.O.unique_wire (h' hc) (h' hd)
    · obtain ⟨i,_,hi⟩ := P.partner hs hw a ha
      exact (hi c hc).trans (hi d hd).symm

lemma loose [Fintype E] (hs : P.Signals b s) (hw : P.RealizesInput b w) (a : Side E)
    (hn : ∀ c, ¬(P.matching hs hw).join a c) :
    1 ≤ P.O.ends a.1 := by
  cases ha : Reports w s a
  · apply P.O.loose
    intro c hc
    exact hn c (.inr ⟨ha,(P.agrees hs hw hc).symm.trans ha,hc⟩)
  · obtain ⟨c,hc,_⟩ := P.partner hs hw a ha
    exact (hn c hc).elim

variable [Group H] {g : ℕ} {A : Alphabet H g}

def project (hs : P.Signals b s) (hw : P.RealizesInput b w)
    (L : P.Lift A) : (P.matching hs hw).Projection A where
  color := P.color
  coord a := L.coord (P.row a)
  turn := L.turn
  link := by
    rintro a c (⟨_,_,he,hn⟩|⟨_,_,hl⟩)
    · exact .inl ⟨congrArg L.coord he,fun hc => hn (P.eq_of_row he hc)⟩
    · exact .inr ⟨_,L.wire hl⟩

end Plan

end FixedHost.Rank.Paired
