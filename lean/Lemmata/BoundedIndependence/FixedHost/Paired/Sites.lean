module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Layers
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Follow a variable through its slots. The group label depends only on
the variable, its color, and its position. Within each layer and group
label we shuffle the last coordinate independently for each color.
-/

namespace Layered
variable {H : Type} [Group H] {l n g : ℕ} (A : Alphabet H g) (ω : Draws H l n)

def rot (c : Color) (t : Layer l) : H :=
  (A.step (c,false)*A.step (c,true))^t.2.val * (if t.1 then A.step (c,false) else 1)

def base (c : Color) (j : Slice H l) : H :=
  j.2 * (rot A c ((slot l c).symm j.1))⁻¹

def lookup (c : Color) (j : Row H l n) : Fibre H n :=
  (base A c j.1,ω (c,j.1) j.2)

def view (a : Side (Tile H l n)) : Slice H l :=
  (slot l a.1.1.1 (a.2,a.1.2),a.1.1.2.1 * rot A a.1.1.1 (a.2,a.1.2))

def site (a : Side (Tile H l n)) : Row H l n :=
  (view A a,(ω (a.1.1.1,view A a)).symm a.1.1.2.2)

def port (j : Row H l n) (c : Color) : Side (Tile H l n) :=
  (((c,lookup A ω c j),((slot l c).symm j.1.1).2),((slot l c).symm j.1.1).1)

@[simp] lemma view_port (j : Row H l n) (c : Color) :
    view A (port A ω j c) = j.1 := by
  simp [view,port,lookup,base]

@[simp] lemma site_port (j : Row H l n) (c : Color) :
    site A ω (port A ω j c) = j := by
  unfold site
  rw [view_port]
  simp [port,lookup]

@[simp] lemma port_site (a : Side (Tile H l n)) :
    port A ω (site A ω a) a.1.1.1 = a := by
  simp [port,site,lookup,base,view]

def faces : Side (Tile H l n) ≃ (Row H l n × Color) where
  toFun a := (site A ω a,a.1.1.1)
  invFun x := port A ω x.1 x.2
  left_inv a := port_site A ω a
  right_inv x := Prod.ext (site_port A ω x.1 x.2) rfl

lemma turn (a : Side (Tile H l n)) :
    (site A ω (other a)).1.2 = (site A ω a).1.2 * A.step (a.1.1.1,false) := by
  obtain ⟨i,b⟩ := a
  cases b <;> simp [site,view,rot,other,mul_assoc,A.twice]

lemma next (c : Color) (i : Fin l) (h : prior i ≠ i) :
    rot A c (false,i) = rot A c (true,prior i) * A.step (c,true) := by
  let z := A.step (c,false)*A.step (c,true)
  change z^i.val * 1 = z^(prior i).val * A.step (c,false) * _
  rw [mul_one,← up i h,pow_succ,mul_assoc]

lemma along {a b : Side (Tile H l n)} (h : (order H l n).forward a b) :
    (site A ω b).1.2 = (site A ω a).1.2 * A.step (a.1.1.1,true) ∧ a.1.1 = b.1.1 := by
  obtain ⟨⟨v,i⟩,s⟩ := b
  obtain ⟨⟨w,j⟩,t⟩ := a
  change t = true ∧ s = false ∧ (v,prior i) = (w,j) ∧ (w,j) ≠ (v,i) at h
  obtain ⟨rfl,rfl,he,hn⟩ := h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  refine ⟨?_,rfl⟩
  exact (congrArg (v.2.1 * ·) (next A v.1 i (fun h => hn (Prod.ext rfl h)))).trans
    (mul_assoc _ _ _).symm

lemma cable {a b : Side (Tile H l n)} (h : (order H l n).wire a b) :
    (site A ω b).1.2 = (site A ω a).1.2 * A.step (a.1.1.1,true) := by
  rcases h with h|h
  · exact (along A ω h).1
  · rw [← (along A ω h).2]
    exact A.back (along A ω h).1

end Layered

end FixedHost.Rank.Paired
