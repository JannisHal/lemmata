module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Letters
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Follow a path of traversed switches. Each switch gives a letter of
type false. A connecting wire adds a letter of type true, whereas a
connection within a row changes the color of the next switch.
-/

namespace Alphabet
variable {H : Type} [Group H] {g : ℕ} (A : Alphabet H g)

def read (w : List Letter) := (w.map A.step).prod

lemma read_append (w v : List Letter) : A.read (w++v) = A.read w * A.read v := by
  simp [read]

@[simp] lemma read_one (a : Letter) : A.read [a] = A.step a := by simp [read]

lemma back {x y : H} {a : Letter} (he : y = x * A.step a) : x = y * A.step a := by
  rw [he,mul_assoc,A.twice,mul_one]

lemma unequal (hg : 2 ≤ g) {x y : H} {a b : Letter}
    (hi : y = x * A.step a) (hj : y = x * A.step b) (hab : a ≠ b) : False := by
  have he : A.step a = A.step b := mul_left_cancel (hi.symm.trans hj)
  have hh := A.long [a,b] (by simp) (List.isChain_pair.mpr hab) (by simp [he,A.twice])
  simp at hh
  omega

def Join (i j : Color) (x y : H) : Prop :=
  (x = y ∧ i ≠ j) ∨ ∃ c : Color, y = x * A.step (c,true)

def Journey (n : ℕ) (i j : Color) (x y : H) : Prop :=
  ∃ w : List Letter, w.head? = some (i,false) ∧ w.getLast? = some (j,false) ∧
    w.IsChain (· ≠ ·) ∧ w.length + 1 ≤ 2*n ∧ y = x*A.read w

variable {A} {i j k l : Color} {x y z u : H} {n m : ℕ}

lemma Journey.one (he : y = x * A.step (i,false)) : A.Journey 1 i i x y := by
  exact ⟨[(i,false)],rfl,rfl,List.IsChain.singleton _,by simp,by simpa using he⟩

lemma Journey.glue (h : A.Journey n i j x y) (h' : A.Journey m k l z u)
    (link : A.Join j k y z) : A.Journey (n+m) i l x u := by
  obtain ⟨w,hw,hw',hc,hn,rfl⟩ := h
  obtain ⟨v,hv,hv',hd,hm,rfl⟩ := h'
  rcases link with ⟨rfl,hjk⟩|⟨c,rfl⟩
  · refine ⟨w++v,by simp [hw],by simp [hv'],hc.append hd ?_,
      by rw [List.length_append]; omega,by rw [read_append,mul_assoc]⟩
    simp [hw',hv,hjk]
  · have hs : ((c,true) :: v).IsChain (· ≠ ·) := hd.cons (by simp [hv])
    refine ⟨w++((c,true)::v),by simp [hw],?_,hc.append hs ?_,
      by rw [List.length_append,List.length_cons]; omega,?_⟩
    · rw [← List.singleton_append, List.getLast?_append,List.getLast?_append,hv']
      rfl
    · simp [hw']
    · rw [read_append,show A.read ((c,true) :: v) = A.step (c,true)*A.read v by simp [read]]
      simp only [mul_assoc]

lemma Journey.close (h : A.Journey n i j x y) (link : A.Join j i y x) : g < 2*n := by
  obtain ⟨w,hw,hw',hc,hn,he⟩ := h
  have hw0 : w ≠ [] := by rintro rfl; simp at hw
  rcases link with ⟨rfl,_⟩|⟨c,hc'⟩
  · have hh := A.long w hw0 hc (mul_left_cancel (he.symm.trans (mul_one _).symm))
    omega
  · have hr : A.read (w++[(c,true)]) = 1 := by
      rw [read_append,read_one]
      apply mul_left_cancel (a := x)
      rw [← mul_assoc,← he,← hc',mul_one]
    have hh := A.long (w++[(c,true)]) (by simp)
      (hc.append (List.IsChain.singleton _) (by simp [hw'])) hr
    simp at hh
    omega

end Alphabet

end FixedHost.Rank.Paired
