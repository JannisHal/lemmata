module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Fill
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
variable [DecidableEq J] (D : Fill J)

omit [DecidableEq J] in
lemma middle_iff (b : Bool) (i : E) (x : Fin 8) (hx : mid x) (v : Venue J E) :
    (F.net s).Adj (node b i x) v ↔
      v = pin b (i,Town.sideOf x) false ∨ v = pin b (i,Town.sideOf x) true := by
  have hn : ∀ x, mid x → terminal x = false := by decide
  have hh : ∀ x, mid x → ∀ y, Town.adjacent x y = true ↔
      y = Town.index (Town.sideOf x) false ∨ y = Town.index (Town.sideOf x) true := by
    decide +kernel
  rw [F.net_node,hn x hx]
  simp only [Bool.false_eq_true,false_and,or_false,pin]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rcases (hh x hx y).mp hy with rfl|rfl <;> simp
  · rintro (rfl|rfl)
    · exact ⟨_,(hh _ hx _).mpr (.inl rfl),rfl⟩
    · exact ⟨_,(hh _ hx _).mpr (.inr rfl),rfl⟩

lemma fits : (F.stretch D).Fits (F.net s) := by
  constructor
  · intro u hu
    obtain ⟨b,⟨i,x⟩|⟨j,y⟩|j⟩ := u
    · change pin (J := J) b (i,Town.sideOf x) false ≠ pin b (i,Town.sideOf x) true
      simp [pin_eq]
    · simp [Fill.gap] at hu
    · change row (E := E) b j 2 ≠ row b (F.R j) 1
      simp
  · intro u hu v
    obtain ⟨b,⟨i,x⟩|⟨j,y⟩|j⟩ := u
    · have h : mid x := by
        by_contra hn
        simp [Fill.gap,hn] at hu
      exact F.middle_iff s b i x h v
    · simp [Fill.gap] at hu
    · exact F.net_guard s b j v

lemma replace_pin (b : Bool) (a : Side E) (k l : Bool) :
    (F.stretch D).Replace (F.net s) (pin b a k) (pin b a l) := by
  have hh : ∀ t u, Town.adjacent (Town.index t u) (center t) = true := by decide
  refine ⟨by simp,by simp,.inr ⟨node b a.1 (center a.2),
    F.inner_edge _ _ _ (hh _ _),F.inner_edge _ _ _ (hh _ _),?_⟩⟩
  simp [Fill.n]
  split <;> decide

lemma replace_self (b : Bool) (j : J) (x : Fin 5) :
    (F.stretch D).Replace (F.net s) (row b j x) (row b j x) :=
  ⟨by simp,by simp,.inl rfl⟩

lemma replace_target (t : Side E → Bool) (b : Bool) (a : Side E) (k : Bool) :
    ∃ u v, (F.net t).Adj u v ∧
      (F.stretch D).Replace (F.net t) (pin b a k) u ∧
      (F.stretch D).Replace (F.net t) (F.target s b a k) v := by
  by_cases hk : k = s a
  · subst k
    rw [target_own]
    exact ⟨_,_,F.net_peer t b a,F.replace_pin t D _ _ _ _,F.replace_pin t D _ _ _ _⟩
  · rw [target,ite_eq_right hk]
    exact ⟨_,_,F.net_contact t b a,F.replace_pin t D _ _ _ _,F.replace_self t D _ _ _⟩

theorem alternative (t : Side E → Bool) : (F.stretch D).Alternative (F.net s) (F.net t) := by
  intro u v ha
  obtain ⟨b,⟨i,x⟩|⟨j,y⟩|j⟩ := u
  · rcases (F.net_node s b i x v).mp ha with ⟨z,hz,rfl⟩|⟨hx,rfl⟩
    · exact .inl (F.inner_edge t b i hz)
    · have he := F.replace_target s D t b (i,Town.sideOf x) (mode x)
      have hh := of_decide_eq_true hx
      change x = Town.index (Town.sideOf x) (mode x) at hh
      right
      simp only [pin,← hh] at he
      exact he
  · rcases (F.net_row s b j y v).mp ha with ⟨z,hz,rfl⟩|rfl
    · exact .inl (F.ring_edge t b j hz)
    · rcases row_cases y with rfl|rfl|⟨c,rfl⟩
      · exact .inl ((F.net_row t _ _ _ _).mpr (.inr (by simp)))
      · exact .inl ((F.net_row t _ _ _ _).mpr (.inr (by simp)))
      · rw [ray_slot]
        have he := F.net_contact t b (F.P.atRow j c)
        simp only [contact,Plan.row_at,Plan.color_at] at he
        exact .inr ⟨_,_,he.symm,F.replace_self t D _ _ _,F.replace_pin t D _ _ _ _⟩
  · exact .inl ((F.net_guard t _ _ _).mpr ((F.net_guard s b j v).mp ha))

end Frame

end FixedHost.Rank.Graphic
