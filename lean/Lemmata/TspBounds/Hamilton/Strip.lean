module

public import Lemmata.TspBounds.Common.Charge
public import Lemmata.TspBounds.Common.Cuts
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Sigma

@[expose] public section

namespace Lemmata.TspBounds

/-! A tie with k+2 internal cities. If chords are present they join
opposite halves in order. The two outer incidences are counted separately. -/
noncomputable section
namespace Hamilton
open Finset TspCount TspCount.Road

structure Strip where
  k : ℕ
  chords : ℕ
  halves : chords = 0 ∨ (2 ≤ chords ∧ k+2 = 2*chords)

namespace Strip
variable (s : Strip)

abbrev Node := Fin (s.k+2)
abbrev Link := Fin (s.k+1) ⊕ Fin s.chords

def lo (i : Fin s.chords) : s.Node :=
  ⟨i.val,by have := s.halves; omega⟩
def hi (i : Fin s.chords) : s.Node :=
  ⟨i.val+s.chords,by have := s.halves; omega⟩

def line : Road s.Node (Fin (s.k+1)) := ⟨Fin.castSucc,Fin.succ⟩
def chord : Road s.Node (Fin s.chords) := ⟨s.lo,s.hi⟩
def road := s.line.join s.chord
def base : s.Link → ℕ := Sum.elim (fun _ => 1) (fun _ => 0)

def last : s.Node := Fin.last (s.k+1)
lemma ne_last : (0 : s.Node) ≠ s.last := by simp [last]

lemma degree_line (x : s.Node) :
    mark x 0 + mark x s.last + s.line.deg (fun _ => 1) x = 2 := by
  have ht : ∑ y : s.Node, mark x y = 1 := by simp [mark]
  have hl := ht
  rw [Fin.sum_univ_succ] at ht
  rw [Fin.sum_univ_castSucc] at hl
  simp only [deg,inc,line,one_mul,sum_add_distrib,last]
  omega

lemma degree_base (x : s.Node) :
    mark x 0 + mark x s.last + s.road.deg s.base x = 2 := by
  rw [road,deg_join]
  have hz : s.chord.deg (s.base ∘ Sum.inr) x = 0 := by simp [deg,base]
  rw [hz,add_zero]
  exact s.degree_line x

lemma degree_chord (x : s.Node) :
    s.chord.deg (fun _ => 1) x = if s.chords = 0 then 0 else 1 := by
  simp only [deg,chord,one_mul,inc,sum_add_distrib]
  rcases s.halves with h|⟨hc,he⟩
  · have : IsEmpty (Fin s.chords) := by rw [h]; infer_instance
    simp [h]
  rw [ite_eq_right (by omega : s.chords ≠ 0)]
  by_cases hx : x.val < s.chords
  · have h₁ (i : Fin s.chords) : mark x (s.lo i) = mark ⟨x.val,hx⟩ i := by
      simp [mark,Fin.ext_iff,lo]
    have h₂ (i : Fin s.chords) : mark x (s.hi i) = 0 := by
      have hn : x ≠ s.hi i := by simp [Fin.ext_iff,hi]; omega
      simp [mark,hn]
    simp only [h₁,h₂,sum_const_zero,add_zero]
    simp [mark]
  · let j : Fin s.chords := ⟨x.val-s.chords,by omega⟩
    have h₁ (i : Fin s.chords) : mark x (s.lo i) = 0 := by
      have hn : x ≠ s.lo i := by simp [Fin.ext_iff,lo]; omega
      simp [mark,hn]
    have h₂ (i : Fin s.chords) : mark x (s.hi i) = mark j i := by
      have hh : x = s.hi i ↔ j = i := by simp [Fin.ext_iff,hi,j]; omega
      simp only [mark,hh]
    simp only [h₁,h₂,sum_const_zero,zero_add]
    simp [mark]

lemma degree_all (x : s.Node) :
    mark x 0 + mark x s.last + s.road.deg (fun _ => 1) x =
      2 + (if s.chords = 0 then 0 else 1) := by
  rw [road,deg_join,← add_assoc]
  exact congrArg₂ (· + ·) (s.degree_line x) (s.degree_chord x)

lemma constant (f : s.Node → Prop) (h : s.road.Stable s.base f) (x : s.Node) :
    f x ↔ f 0 := by
  have ha (j : Fin (s.k+1)) : f j.castSucc ↔ f j.succ := h (.inl j) (by exact Nat.zero_lt_one)
  obtain ⟨x,hx⟩ := x
  induction x with
  | zero => rfl
  | succ x ih =>
    let j : Fin (s.k+1) := ⟨x,by omega⟩
    exact (ha j).symm.trans (ih (by omega))

lemma simple (i : s.Link) : s.road.src i ≠ s.road.dst i := by
  rcases i with i|i
  · change i.castSucc ≠ i.succ
    simp [Fin.ext_iff]
  · change s.lo i ≠ s.hi i
    simp [Fin.ext_iff,lo,hi]
    have := i.isLt; omega

lemma unique (i j : s.Link) (h : s.road.Touches i (s.road.src j) (s.road.dst j)) :
    i = j := by
  have ht := s.halves
  rcases i with i|i <;> rcases j with j|j <;>
    simp [Touches,road,join,line,chord,lo,hi,Fin.ext_iff] at h ⊢ <;> omega

end Strip
end Hamilton
