module

public import Lemmata.BoundedIndependence.FixedHost.Circuit
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Deriving switch data from a retained subgraph of a tour. -/
namespace FixedHost
open Finset
variable {X : Type} [Fintype X] [DecidableEq X]

structure Tile (X : Type) where
  pt : Fin 8 ↪ X
  before : X
  after : X
  cs : Finset X
  ds : Finset X
  outside : ∀ i, before ≠ pt i
  afterOut : ∀ i, after ≠ pt i
  cs1 : pt 1 ∉ cs
  cs3 : pt 3 ∉ cs
  ds4 : pt 4 ∉ ds
  ds6 : pt 6 ∉ ds

/-- Only legal neighbors of the eight cities can survive deletion. -/
structure Wired (G : SubtourFree X) (t : Tile X) : Prop where
  at0 : ∀ y, 0 < G.w (t.pt 0) y → y = t.pt 1 ∨ y = t.pt 4 ∨ y = t.before
  at1 : ∀ y, 0 < G.w (t.pt 1) y → y = t.pt 0 ∨ y = t.pt 2
  at2 : ∀ y, 0 < G.w (t.pt 2) y → y = t.pt 1 ∨ y = t.pt 3 ∨ y ∈ t.cs
  at3 : ∀ y, 0 < G.w (t.pt 3) y → y = t.pt 2 ∨ y = t.pt 4 ∨ y = t.pt 7
  at4 : ∀ y, 0 < G.w (t.pt 4) y → y = t.pt 3 ∨ y = t.pt 5 ∨ y = t.pt 0
  at5 : ∀ y, 0 < G.w (t.pt 5) y → y = t.pt 4 ∨ y = t.pt 6 ∨ y ∈ t.ds
  at6 : ∀ y, 0 < G.w (t.pt 6) y → y = t.pt 5 ∨ y = t.pt 7
  at7 : ∀ y, 0 < G.w (t.pt 7) y → y = t.pt 6 ∨ y = t.pt 3 ∨ y = t.after

lemma SubtourFree.deg_pair (G : SubtourFree X) (x a b : X) (E : Finset X)
    (hne : a ≠ b) (ha : a ∉ E) (hb : b ∉ E)
    (hc : ∀ y, 0 < G.w x y → y = a ∨ y = b ∨ y ∈ E) :
    G.deg x = G.w x a + G.w x b + G.count x E := by
  have eq := G.count_eq_deg (x := x) (S := insert a (insert b E)) (by simpa using hc)
  have he : a ∉ insert b E := by simp [hne,ha]
  simp only [SubtourFree.count, sum_insert he, sum_insert hb, ← add_assoc] at eq
  exact eq.symm

namespace Wired
variable {G : SubtourFree X} {t : Tile X} (H : Wired G t)
include H

lemma degree0 : G.deg (t.pt 0) =
    G.w (t.pt 0) (t.pt 1) + G.w (t.pt 0) (t.pt 4) + G.w (t.pt 0) t.before := by
  have h := G.deg_pair (t.pt 0) (t.pt 1) (t.pt 4) {t.before}
    (by simp) (by simp [Ne.symm (t.outside 1)]) (by simp [Ne.symm (t.outside 4)])
    (by simpa using H.at0)
  simpa [SubtourFree.count] using h

lemma degree1 : G.deg (t.pt 1) =
    G.w (t.pt 0) (t.pt 1) + G.w (t.pt 1) (t.pt 2) := by
  have h := G.deg_pair (t.pt 1) (t.pt 0) (t.pt 2) ∅
    (by simp) (by simp) (by simp)
    (by simpa using H.at1)
  simpa [SubtourFree.count, G.symm (t.pt 1) (t.pt 0)] using h

lemma degree2 : G.deg (t.pt 2) =
    G.w (t.pt 1) (t.pt 2) + G.w (t.pt 2) (t.pt 3) + G.count (t.pt 2) t.cs := by
  have h := G.deg_pair (t.pt 2) (t.pt 1) (t.pt 3) t.cs
    (by simp) t.cs1 t.cs3
    (by simpa using H.at2)
  simpa only [G.symm (t.pt 2) (t.pt 1)] using h

lemma degree3 : G.deg (t.pt 3) =
    G.w (t.pt 2) (t.pt 3) + G.w (t.pt 3) (t.pt 4) + G.w (t.pt 3) (t.pt 7) := by
  have h := G.deg_pair (t.pt 3) (t.pt 2) (t.pt 4) {t.pt 7}
    (by simp) (by simp) (by simp)
    (by simpa using H.at3)
  simpa [SubtourFree.count, G.symm (t.pt 3) (t.pt 2)] using h

lemma degree4 : G.deg (t.pt 4) =
    G.w (t.pt 3) (t.pt 4) + G.w (t.pt 4) (t.pt 5) + G.w (t.pt 0) (t.pt 4) := by
  have h := G.deg_pair (t.pt 4) (t.pt 3) (t.pt 5) {t.pt 0}
    (by simp) (by simp) (by simp)
    (by simpa using H.at4)
  simpa [SubtourFree.count, G.symm (t.pt 4) (t.pt 3), G.symm (t.pt 4) (t.pt 0)] using h

lemma degree5 : G.deg (t.pt 5) =
    G.w (t.pt 4) (t.pt 5) + G.w (t.pt 5) (t.pt 6) + G.count (t.pt 5) t.ds := by
  have h := G.deg_pair (t.pt 5) (t.pt 4) (t.pt 6) t.ds
    (by simp) t.ds4 t.ds6
    (by simpa using H.at5)
  simpa only [G.symm (t.pt 5) (t.pt 4)] using h

lemma degree6 : G.deg (t.pt 6) =
    G.w (t.pt 5) (t.pt 6) + G.w (t.pt 6) (t.pt 7) := by
  have h := G.deg_pair (t.pt 6) (t.pt 5) (t.pt 7) ∅
    (by simp) (by simp) (by simp)
    (by simpa using H.at6)
  simpa [SubtourFree.count, G.symm (t.pt 6) (t.pt 5)] using h

lemma degree7 : G.deg (t.pt 7) =
    G.w (t.pt 6) (t.pt 7) + G.w (t.pt 3) (t.pt 7) + G.w (t.pt 7) t.after := by
  have h := G.deg_pair (t.pt 7) (t.pt 6) (t.pt 3) {t.after}
    (by simp) (by simp [Ne.symm (t.afterOut 6)]) (by simp [Ne.symm (t.afterOut 3)])
    (by simpa using H.at7)
  simpa [SubtourFree.count, G.symm (t.pt 7) (t.pt 6), G.symm (t.pt 7) (t.pt 3)] using h

omit H [DecidableEq X] in
lemma cycleLeft (G : SubtourFree X) (t : Tile X) :
    G.w (t.pt 0) (t.pt 1) + G.w (t.pt 1) (t.pt 2) + G.w (t.pt 2) (t.pt 3) +
    G.w (t.pt 3) (t.pt 4) + G.w (t.pt 0) (t.pt 4) < 5 := by
  have hc := G.induced_cut t.pt {0,1,2,3,4} (by simp) ⟨_, t.outside⟩
  simp [sum_insert, card_insert_of_notMem] at hc
  have := G.symm (t.pt 0) (t.pt 1)
  have := G.symm (t.pt 1) (t.pt 2)
  have := G.symm (t.pt 2) (t.pt 3)
  have := G.symm (t.pt 3) (t.pt 4)
  have := G.symm (t.pt 0) (t.pt 4)
  omega

omit H [DecidableEq X] in
lemma cycleRight (G : SubtourFree X) (t : Tile X) :
    G.w (t.pt 3) (t.pt 4) + G.w (t.pt 4) (t.pt 5) + G.w (t.pt 5) (t.pt 6) +
    G.w (t.pt 6) (t.pt 7) + G.w (t.pt 3) (t.pt 7) < 5 := by
  have hc := G.induced_cut t.pt {3,4,5,6,7} (by simp) ⟨_, t.outside⟩
  simp [sum_insert, card_insert_of_notMem] at hc
  have := G.symm (t.pt 3) (t.pt 4)
  have := G.symm (t.pt 4) (t.pt 5)
  have := G.symm (t.pt 5) (t.pt 6)
  have := G.symm (t.pt 6) (t.pt 7)
  have := G.symm (t.pt 3) (t.pt 7)
  omega

omit H [DecidableEq X] in
lemma cycleRing (G : SubtourFree X) (t : Tile X) :
    G.w (t.pt 0) (t.pt 1) + G.w (t.pt 1) (t.pt 2) + G.w (t.pt 2) (t.pt 3) +
    G.w (t.pt 3) (t.pt 7) + G.w (t.pt 6) (t.pt 7) + G.w (t.pt 5) (t.pt 6) +
    G.w (t.pt 4) (t.pt 5) + G.w (t.pt 0) (t.pt 4) < 8 := by
  have hc := G.induced_cut t.pt {0,1,2,3,4,5,6,7} (by simp) ⟨_, t.outside⟩
  simp [sum_insert, card_insert_of_notMem] at hc
  have := G.symm (t.pt 0) (t.pt 1)
  have := G.symm (t.pt 1) (t.pt 2)
  have := G.symm (t.pt 2) (t.pt 3)
  have := G.symm (t.pt 4) (t.pt 5)
  have := G.symm (t.pt 5) (t.pt 6)
  have := G.symm (t.pt 6) (t.pt 7)
  have := G.symm (t.pt 0) (t.pt 4)
  have := G.symm (t.pt 3) (t.pt 7)
  omega

def readout (H : Wired G t) : Switch where
  p := G.w (t.pt 0) t.before
  q := G.w (t.pt 7) t.after
  c := G.count (t.pt 2) t.cs
  d := G.count (t.pt 5) t.ds
  x01 := G.w (t.pt 0) (t.pt 1)
  x12 := G.w (t.pt 1) (t.pt 2)
  x23 := G.w (t.pt 2) (t.pt 3)
  x34 := G.w (t.pt 3) (t.pt 4)
  x45 := G.w (t.pt 4) (t.pt 5)
  x56 := G.w (t.pt 5) (t.pt 6)
  x67 := G.w (t.pt 6) (t.pt 7)
  x04 := G.w (t.pt 0) (t.pt 4)
  x37 := G.w (t.pt 3) (t.pt 7)
  p_le := G.binary _ _
  q_le := G.binary _ _
  h01 := G.binary _ _
  h12 := G.binary _ _
  h23 := G.binary _ _
  h34 := G.binary _ _
  h45 := G.binary _ _
  h56 := G.binary _ _
  h67 := G.binary _ _
  h04 := G.binary _ _
  h37 := G.binary _ _
  deg0 := by rw [← H.degree0]; exact G.deg_le _
  deg1 := by rw [← H.degree1]; exact G.deg_le _
  deg2 := by rw [← H.degree2]; exact G.deg_le _
  deg3 := by rw [← H.degree3]; exact G.deg_le _
  deg4 := by rw [← H.degree4]; exact G.deg_le _
  deg5 := by rw [← H.degree5]; exact G.deg_le _
  deg6 := by rw [← H.degree6]; exact G.deg_le _
  deg7 := by rw [← H.degree7]; exact G.deg_le _
  noLeft := cycleLeft G t
  noRight := cycleRight G t
  noRing := cycleRing G t

lemma sum_deficit :
    H.readout.deficit = ∑ k : Fin 8, G.loss (t.pt k) := by
  have hsum : (∑ k : Fin 8, G.loss (t.pt k)) + (∑ k : Fin 8, G.deg (t.pt k)) = 16 := by
    rw [← sum_add_distrib, sum_const_nat (m := 2) (fun k _ => G.loss_add _)]
    simp
  have hdeg : (∑ k : Fin 8, G.deg (t.pt k)) =
      G.deg (t.pt 0) + G.deg (t.pt 1) + G.deg (t.pt 2) + G.deg (t.pt 3) +
      G.deg (t.pt 4) + G.deg (t.pt 5) + G.deg (t.pt 6) + G.deg (t.pt 7) := by
    simp [Fin.sum_univ_succ, Nat.add_assoc]
  rw [hdeg, H.degree0, H.degree1, H.degree2, H.degree3, H.degree4, H.degree5, H.degree6, H.degree7] at hsum
  simp only [Switch.deficit,readout]
  omega

lemma full (hc : H.readout.deficit = 0) (k : Fin 8) : G.deg (t.pt k) = 2 := by
  rw [H.sum_deficit] at hc
  have := sum_eq_zero_iff.mp hc k (mem_univ _)
  have := G.loss_add (t.pt k)
  omega

end Wired
end FixedHost
