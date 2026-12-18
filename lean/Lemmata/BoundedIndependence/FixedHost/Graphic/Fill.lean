module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Net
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
Extra vertices all go on a single guard path. That path is
disjoint from every possible rerouting of a changing edge.
-/
structure Fill (J : Type) where
  anchor : J
  extra : ℕ
  regular : Bool

namespace Fill
variable {J E : Type} [DecidableEq J] (D : Fill J)

def pad (b : Bool) (j : J) : ℕ :=
  if b = false ∧ j = D.anchor then D.extra else 0

def n : ℕ := if D.regular then 3 else 0

def gap : Venue J E → ℕ
  | (_, .inl (_,x)) => if mid x then D.n else 0
  | (_, .inr (.inl _)) => 0
  | (b, .inr (.inr j)) => D.n + D.pad b j

@[simp] lemma gap_node (b : Bool) (i : E) (x : Fin 8) :
    D.gap (node b i x) = if mid x then D.n else 0 := rfl
@[simp] lemma gap_row (b : Bool) (j : J) (x : Fin 5) :
    D.gap (row (E := E) b j x) = 0 := rfl
@[simp] lemma gap_guard (b : Bool) (j : J) :
    D.gap (guard (E := E) b j) = D.n + D.pad b j := rfl
@[simp] lemma gap_pin (b : Bool) (a : Side E) (k : Bool) :
    D.gap (pin b a k) = 0 := by simp [pin]

lemma gap_sum [Fintype J] [Fintype E] (he : 2*Fintype.card E = 3*Fintype.card J) :
    (∑ x : Venue J E, D.gap x) = 8*D.n*Fintype.card J + D.extra := by
  have hh (b : Bool) (i : E) : (∑ x, D.gap (node b i x)) = 2*D.n := by
    have hu : (univ : Finset (Fin 8)) = {0,1,2,3,4,5,6,7} := by decide
    rw [hu]
    simp [mid,sum_insert,two_mul]
  rw [Venue.sums,Fintype.sum_bool]
  simp only [hh,gap_row,gap_guard,sum_add_distrib]
  have h := congrArg (· * D.n) he
  simp [pad]
  nlinarith

end Fill
namespace Frame
variable {J E X : Type} [DecidableEq E] (F : Frame J E X)
    (s : Side E → Bool) (K : Pattern J E)

variable [DecidableEq J] (D : Fill J)

def endAt (u : Bool) : Venue J E → Venue J E
  | (b,.inl (i,x)) => node b i (Town.index (Town.sideOf x) u)
  | (b,.inr (.inl (j,x))) => row b j x
  | (b,.inr (.inr j)) => if u then row b (F.R j) 1 else row b j 2

def stretch : Stretch (Venue J E) where
  gap := D.gap
  l := F.endAt false
  r := F.endAt true

@[simp] lemma stretch_gap (u : Venue J E) : (F.stretch D).gap u = D.gap u := rfl

lemma size [Fintype J] [Fintype E] (he : 2*Fintype.card E = 3*Fintype.card J) :
    Fintype.card (F.stretch D).City = scale D.regular*Fintype.card J + D.extra := by
  rw [Stretch.size,Venue.card he]
  change (∑ x : Venue J E, D.gap x) + _ = _
  rw [D.gap_sum he]
  cases h : D.regular <;> simp [scale,Fill.n,h] <;> omega

lemma lengths (hr : D.regular = true) (hp : D.extra % 2 = 0) :
    (F.stretch D).EvenLengths := by
  intro u
  rw [stretch_gap]
  obtain ⟨b,⟨i,x⟩|⟨j,y⟩|j⟩ := u
  · simp only [Fill.gap,Fill.n,hr,ite_true]
    split
    · exact fun _ => ⟨2,le_rfl,rfl⟩
    · simp
  · simp [Fill.gap]
  · simp only [Fill.gap,Fill.n,hr,ite_true,Fill.pad]
    intro _
    split
    · exact ⟨2+D.extra/2,by omega,by omega⟩
    · exact ⟨2,le_rfl,rfl⟩

lemma unchanged (hr : D.regular = true) (u : Venue J E) (hu : (F.stretch D).gap u = 0) :
    DegreeAt (F.net s) u 3 := by
  obtain ⟨b,⟨i,x⟩|⟨j,y⟩|j⟩ := u
  · have hh := F.node_degree s b i x
    simp [Fill.gap,Fill.n,hr] at hu
    simp only [hu,Bool.false_eq_true,ite_false] at hh
    exact hh
  · exact F.row_degree s b j y
  · simp [Fill.gap,Fill.n,hr] at hu

end Frame

end FixedHost.Rank.Graphic
