module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Frame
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

lemma move_node (b : Bool) (i : E) (x : Fin 8) (v : Venue J E) :
    F.Move s K (node b i x) v ↔ (∃ y, K.inner i x y ∧ v = node b i y) ∨
    (terminal x ∧ K.use i (mode x) ∧ v = F.target s b (i,Town.sideOf x) (mode x)) :=
  Iff.rfl

lemma move_row (b : Bool) (j : J) (x : Fin 5) (v : Venue J E) :
    F.Move s K (row b j x) v ↔ (∃ y, K.ring j x y ∧ v = row b j y) ∨
    (F.exitAt s K j x ∧ v = F.ray s b j x) := Iff.rfl

lemma move_guard (b : Bool) (j : J) (v : Venue J E) :
    F.Move s K (guard b j) v ↔ v = row b j 2 ∨ v = row b (F.R j) 1 := Iff.rfl

lemma out_pin (b : Bool) (a : Side E) (k : Bool) (h : K.use a.1 k) :
    F.Move s K (pin b a k) (F.target s b a k) := by
  rw [pin,F.move_node]
  exact .inr (by simp [h])

lemma out_contact (b : Bool) (a : Side E) (h : K.use a.1 (!s a)) :
    F.Move s K (F.contact b a) (pin b a (!s a)) := by
  rw [contact,F.move_row]
  exact .inr (by simp [h])

variable {F s K}

lemma Consistent.matched (h : F.Consistent s K) (b : Bool) (a : Side E) :
    K.use (mate F.P.O b a).2.1 (s (mate F.P.O b a).2) = K.use a.1 (s a) := by
  rcases mate_cases F.P.O b a with ⟨d,hd,he⟩|⟨_,he⟩
  · rw [he]
    exact (h.wire _ _ hd).symm
  · rw [he]

lemma Consistent.back (h : F.Consistent s K) (b : Bool) (a : Side E) (k : Bool)
    (hu : K.use a.1 k) : F.Move s K (F.target s b a k) (pin b a k) := by
  by_cases hk : k = s a
  · subst k
    rw [target_own]
    have hm := F.out_pin s K (mate F.P.O b a).1 (mate F.P.O b a).2
      (s (mate F.P.O b a).2) ((h.matched b a).trans hu)
    rw [target_own] at hm
    simpa only [peer,mate_twice] using hm
  · have he : k = !(s a) := by cases hs : s a <;> cases k <;> simp_all
    subst k
    rw [target_row]
    exact F.out_contact s K b a hu

lemma Consistent.symm (h : F.Consistent s K) (u v : Venue J E) :
    F.Move s K u v → F.Move s K v u := by
  refine Venue.cases u (fun u => F.Move s K u v → F.Move s K v u) ?_ ?_ ?_
  · intro b i x
    rw [move_node]
    rintro (⟨y,hy,rfl⟩|⟨hx,hu,rfl⟩)
    · rw [move_node]
      exact .inl ⟨x,(h.inner _ _ _).trans hy,rfl⟩
    · have he := h.back b (i,Town.sideOf x) (mode x) hu
      have hh := of_decide_eq_true hx
      change x = Town.index (Town.sideOf x) (mode x) at hh
      simpa only [pin,← hh] using he
  · intro b j x
    rw [move_row]
    rintro (⟨y,hy,rfl⟩|⟨hu,rfl⟩)
    · rw [move_row]
      exact .inl ⟨x,(h.ring _ _ _).trans hy,rfl⟩
    · rcases row_cases x with rfl|rfl|⟨c,rfl⟩
      · rw [ray_one,move_guard]
        exact .inr (by simp)
      · rw [ray_two,move_guard]
        exact .inl rfl
      · rw [exit_slot] at hu
        rw [ray_slot]
        simpa [contact] using F.out_pin s K b (F.P.atRow j c) _ hu
  · intro b j
    rw [move_guard]
    rintro (rfl|rfl) <;> rw [move_row] <;> exact .inr (by simp)

lemma Consistent.irrefl (h : F.Consistent s K) (u : Venue J E) :
    ¬F.Move s K u u := by
  refine Venue.cases u (fun u => ¬F.Move s K u u) ?_ ?_ ?_
  · intro b i x
    rw [move_node]
    rintro (⟨y,hy,he⟩|⟨_,_,he⟩)
    · obtain rfl := ((node_eq _ _ _ _ _ _).mp he).2.2
      simp [h.inner_zero] at hy
    · exact F.off_node s b (i,Town.sideOf x) _ x he.symm
  · intro b j x
    rw [move_row]
    rintro (⟨y,hy,he⟩|⟨_,he⟩)
    · obtain rfl := ((row_eq _ _ _ _ _ _).mp he).2.2
      simp [h.ring_zero] at hy
    · exact F.off_row s b j x x he.symm
  · intro b j
    rw [move_guard]
    simp [Venue.guard,row]

def graph (h : F.Consistent s K) : SimpleGraph (Venue J E) where
  Adj := F.Move s K
  symm := ⟨h.symm⟩
  loopless := ⟨h.irrefl⟩

def net (F : Frame J E X) (s : Side E → Bool) := graph (F.all_ok s)

end Frame

end FixedHost.Rank.Graphic
