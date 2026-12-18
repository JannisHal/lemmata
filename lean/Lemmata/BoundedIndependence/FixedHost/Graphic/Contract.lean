module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Clusters
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Contraction when each nontrivial cluster has two ports.
A marked cluster loses one possible external edge. Its missing
internal edge suffices to pay for that loss.
-/
namespace Clusters

variable {V W : Type} [Fintype W] {P : Clusters V W} {D : SubtourFree W}

structure Ports (P : Clusters V W) (D : SubtourFree W) where
  l : V → V
  r : V → V
  single : ∀ i j, i ≠ j → P.cross D i j ≤ 1
  contacts : ∀ i, 1 < (P.cell i).card →
    ∀ j, i ≠ j → 0 < P.cross D i j → j = l i ∨ j = r i

namespace Ports

variable [DecidableEq V] (H : Ports P D)

def raw : Links V where
  w i j := if i = j then 0 else P.cross D i j
  symm i j := by rw [P.cross_comm D i j]; simp only [eq_comm]
  zero i := by simp
  binary i j := by split; decide; exact H.single _ _ ‹_›

lemma support (i j : V) (h : 0 < H.raw.w i j) :
    i ≠ j ∧ 0 < P.cross D i j := by
  by_cases e : i = j
  · simp [raw,e] at h
  · exact ⟨e,by simpa [raw,e] using h⟩

lemma separate (S : Finset V) {i : V} (hi : i ∈ S) :
    (∑ j ∈ S, H.raw.w i j) + P.cross D i i = ∑ j ∈ S, P.cross D i j := by
  have he : P.cross D i i = ∑ j ∈ S, if j = i then P.cross D i j else 0 := by
    simp [hi]
  rw [he,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : i = j
  · simp [raw,h]
  · simp [raw,h,Ne.symm h]

variable [Fintype V]

def cutLinks := H.raw.trim (P.broken D) H.r

lemma cut_le (i j : V) : H.cutLinks.w i j ≤ H.raw.w i j :=
  H.raw.trim_le _ _ _ _

lemma damaged (S : Finset V) {i : V} (hi : i ∈ P.broken D) :
    (∑ j ∈ S, H.cutLinks.w i j) ≤ 1 := by
  have ha (j : V) (hh : 0 < H.raw.w i j) : j = H.l i ∨ j = H.r i :=
    H.contacts i (P.broken_large D i hi) j (H.support i j hh).1 (H.support i j hh).2
  have hb (j : V) : H.cutLinks.w i j ≤ if j = H.l i then 1 else 0 := by
    split
    · exact H.cutLinks.binary _ _
    · rename_i hn
      by_contra! h
      exact hn (H.raw.only_one hi H.l H.r ha j h)
  have hc := sum_le_sum (s := S) fun j _ => hb j
  rw [sum_ite_eq'] at hc
  split at hc <;> omega

variable [DecidableEq W]

lemma undamaged (S : Finset V) {i : V} (hi : i ∉ P.broken D) :
    (∑ j ∈ S, H.cutLinks.w i j) ≤ 2 := by
  have hb := sum_le_sum (s := S) fun j _ => H.cut_le i j
  have hc := sum_le_sum_of_subset (f := H.raw.w i) (subset_univ S)
  have hd := H.separate univ (mem_univ i)
  have he := P.cross_cap D i
  simp [broken] at hi
  omega

lemma degree (S : Finset V) (i : V) : (∑ j ∈ S, H.cutLinks.w i j) ≤ 2 := by
  by_cases hi : i ∈ P.broken D
  · exact (H.damaged S hi).trans (by decide)
  · exact H.undamaged S hi

omit [Fintype V] in
lemma total (S : Finset V) :
    H.raw.weight S + (∑ i ∈ S, P.cross D i i) =
      ∑ x ∈ P.big S, ∑ y ∈ P.big S, D.w x y := by
  rw [← P.cross_total, Links.weight,← sum_add_distrib]
  exact sum_congr rfl fun _ hi => H.separate _ hi

lemma cut (S : Finset V) (hs : S.Nonempty) (ho : ∃ i, i ∉ S) :
    H.cutLinks.weight S + 2 ≤ 2*S.card := by
  by_cases h : ∃ i ∈ S, i ∈ P.broken D
  · obtain ⟨i,hi,hb⟩ := h
    obtain ⟨k,hk⟩ := H.cutLinks.even S
    have hh := sum_lt_sum (s := S) (fun j _ => H.degree S j)
      ⟨i,hi,(H.damaged S hb).trans_lt (by decide)⟩
    rw [sum_const,smul_eq_mul] at hh
    unfold Links.weight at *
    omega
  · push Not at h
    have hi : ∀ i ∈ S, 2*(P.cell i).card ≤ P.cross D i i + 2 := by
      intro i hi
      simpa [broken] using h i hi
    have hc := D.cut (P.big S) (P.big_in hs) (P.big_out ho)
    rw [← H.total,P.big_card,Finset.mul_sum] at hc
    have hd := sum_le_sum hi
    rw [sum_add_distrib,sum_const,smul_eq_mul] at hd
    have he : H.cutLinks.weight S ≤ H.raw.weight S :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => H.cut_le i j
    omega

def projection : SubtourFree V where
  w := H.cutLinks.w
  symm := H.cutLinks.symm
  zero := H.cutLinks.zero
  binary := H.cutLinks.binary
  cap := H.degree univ
  cut := H.cut

lemma inherited {i j : V} (hh : 0 < H.projection.w i j) :
    i ≠ j ∧ 0 < P.cross D i j :=
  H.support i j (hh.trans_le (H.cut_le i j))

lemma full_loss {T : Type} [Fintype T] (A : SubtourFree T) :
    (∑ i, A.loss i) + (∑ i, ∑ j, A.w i j) = 2*Fintype.card T := by
  rw [← sum_add_distrib]
  exact (sum_congr rfl (fun i _ => A.loss_add i)).trans (by simp [mul_comm])

/-- The projected solution has at most as many missing incident edges. -/
theorem conservation [Nontrivial V] : (∑ i, H.projection.loss i) ≤ ∑ x, D.loss x := by
  have hc := H.total univ
  rw [P.big_all] at hc
  have hb := P.budget D
  have hd := H.raw.total_loss (P.broken D) H.r
  change _ ≤ H.cutLinks.weight univ + _ at hd
  have hp := full_loss H.projection
  change (∑ i, H.projection.loss i) + H.cutLinks.weight univ = _ at hp
  have hs := full_loss D
  omega

end Ports
end Clusters

end FixedHost.Rank.Graphic
