module

public import Lemmata.BoundedIndependence.LPPCP.Graphic.Core

/-! Simultaneous path substitution. The length here counts new vertices.
A subcubic path has 1+q vertices. For cubic instances use 4+2q vertices
and a matching between the two halves. Only guard paths may be padded. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Graphic

structure Network (A R : Type) extends Frame A R where
  cubic : Bool
  extra : R → ℕ

namespace Network
open Core
variable {A R : Type} (P : Network A R)

abbrev Link (A R : Type) := A ⊕ R

def pad : Link A R → ℕ
  | .inl _ => 0
  | .inr j => P.extra j

def n (l : Link A R) := if P.cubic then 3+2*P.pad l else P.pad l
abbrev Ix (l : Link A R) := Fin (P.n l + 1)
abbrev V := Core A R ⊕ (Σ l, P.Ix l)
abbrev atCore (x : Core A R) : P.V := .inl x
abbrev mid (l : Link A R) (i : P.Ix l) : P.V := .inr ⟨l,i⟩

@[simp] lemma mid_eq (l : Link A R) (i j : P.Ix l) : P.mid l i = P.mid l j ↔ i = j := by simp [mid]

def stop (l : Link A R) (b : Bool) : P.Ix l := if b then Fin.last _ else 0

def left (l : Link A R) (i : P.Ix l) : P.V :=
  if h : i.val = 0 then P.atCore (P.port l false) else P.mid l ⟨i.val-1,by omega⟩

def right (l : Link A R) (i : P.Ix l) : P.V :=
  if h : i.val = P.n l then P.atCore (P.port l true) else P.mid l ⟨i.val+1,by omega⟩

def across (l : Link A R) (i : P.Ix l) : P.Ix l :=
  if h : P.cubic then
    if _ : i.val < 2+P.pad l then ⟨i.val+(2+P.pad l),by simp [n,h]; omega⟩
    else ⟨i.val-(2+P.pad l),by omega⟩
  else i

lemma across_twice (l : Link A R) (i : P.Ix l) : P.across l (P.across l i) = i := by
  by_cases h : P.cubic
  · have hn : i.val < 3+2*P.pad l+1 := by simpa [n,h] using (show i.val < P.n l+1 from i.isLt)
    have hv (j : P.Ix l) : (P.across l j).val = if j.val < 2+P.pad l then j.val+(2+P.pad l) else j.val-(2+P.pad l) := by
      simp only [across,dite_eq_left h]; split <;> rfl
    apply Fin.ext; rw [hv,hv]; split_ifs <;> omega
  · simp [across,h]

lemma across_far (h : P.cubic) (l : Link A R) (i : P.Ix l) :
    (P.across l i).val+1 < i.val ∨ i.val+1 < (P.across l i).val := by
  simp only [across,dite_eq_left h]; split <;> dsimp <;> omega

lemma consecutive {l : Link A R} {i j : P.Ix l} (h : i.val+1 = j.val) :
    P.right l i = P.mid l j ∧ P.left l j = P.mid l i := by
  have h₁ : i.val ≠ P.n l := by omega
  have h₂ : j.val ≠ 0 := by omega
  simp [right,left,h₁,h₂,Fin.ext_iff,h]; omega

lemma ends_ne (l : Link A R) (i : P.Ix l) : P.left l i ≠ P.right l i := by
  unfold left right; split_ifs <;> simp [atCore,mid,P.port_ne,Fin.ext_iff]

lemma chord_ne (h : P.cubic) (l : Link A R) (i : P.Ix l) :
    P.mid l (P.across l i) ≠ P.left l i ∧ P.mid l (P.across l i) ≠ P.right l i := by
  have := P.across_far h l i
  unfold left right; split_ifs <;> simp [atCore,mid,Fin.ext_iff] <;> omega

/-- The selected neighbors of an internal path vertex. -/
def line (l : Link A R) (i : P.Ix l) : Finset P.V :=
  if P.cubic then {P.mid l (P.across l i),P.left l i,P.right l i} else {P.left l i,P.right l i}

lemma mem_line {l : Link A R} {i : P.Ix l} {x : P.V} : x ∈ P.line l i ↔
    x = P.left l i ∨ x = P.right l i ∨ P.cubic ∧ x = P.mid l (P.across l i) := by
  unfold line; split <;> simp_all only [mem_insert,mem_singleton] <;> tauto

lemma line_card (l : Link A R) (i : P.Ix l) : (P.line l i).card = if P.cubic then 3 else 2 := by
  by_cases h : P.cubic
  · simp [line,h,(P.chord_ne h l i).1,(P.chord_ne h l i).2,P.ends_ne]
  · simp [line,h,P.ends_ne]

lemma line_irrefl (l : Link A R) (i : P.Ix l) : P.mid l i ∉ P.line l i := by
  rw [P.mem_line]; rintro (he|he|⟨hc,he⟩)
  · unfold left at he; split at he <;> simp [mid,atCore,Fin.ext_iff] at he; omega
  · unfold right at he; split at he <;> simp [mid,atCore,Fin.ext_iff] at he
  · have := P.across_far hc l i; rw [← (P.mid_eq ..).mp he] at this; omega

lemma line_core (l : Link A R) (i : P.Ix l) (x : Core A R) :
    P.atCore x ∈ P.line l i ↔ ∃ b, x = P.port l b ∧ i = P.stop l b := by
  rw [P.mem_line,Bool.exists_bool]; unfold left right
  have hz : i = P.stop l false ↔ i.val = 0 := Fin.ext_iff
  have hn : i = P.stop l true ↔ i.val = P.n l := Fin.ext_iff
  rw [hz,hn]; split_ifs <;> simp [atCore] <;> grind

lemma line_symm {l k : Link A R} {i : P.Ix l} {j : P.Ix k} (h : P.mid k j ∈ P.line l i) :
    P.mid l i ∈ P.line k j := by
  have he : k = l := by
    rcases (P.mem_line.mp h) with h|h|⟨_,h⟩
    · unfold left at h; split at h
      · contradiction
      · exact congrArg Sigma.fst (Sum.inr.inj h)
    · unfold right at h; split at h
      · contradiction
      · exact congrArg Sigma.fst (Sum.inr.inj h)
    · exact congrArg Sigma.fst (Sum.inr.inj h)
  subst k
  rw [P.mem_line]; rcases (P.mem_line.mp h) with h|h|⟨hc,h⟩
  · right; left; apply (P.consecutive (i := j) (j := i) ?_).1.symm
    unfold left at h; split at h <;> simp [mid,atCore,Fin.ext_iff] at h; omega
  · left; apply (P.consecutive (i := i) (j := j) ?_).2.symm
    unfold right at h; split at h <;> simp [mid,atCore,Fin.ext_iff] at h; omega
  · right; right; rw [(P.mid_eq ..).mp h,P.across_twice]; exact ⟨hc,rfl⟩

end Network
end LPPCP.Graphic
