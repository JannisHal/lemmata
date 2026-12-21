module

public import Lemmata.RelativeNash.Sharp

@[expose] public section

/-!
Elementary identities for finite distributions on products. Conditional
distributions on empty blocks are arbitrary. All positive-mass assumptions
needed to transfer support bounds are stated at the point of use.
-/

noncomputable section
namespace Lemmata.RelativeNash
open Finset

variable {I J : Type} [Fintype I] [Fintype J]

def suppSize (p : I → ℝ) : ℕ := (univ.filter fun i => 0 < p i).card

lemma small_iff {p : I → ℝ} {k : ℕ} : Small k p ↔ suppSize p ≤ k := by
  constructor
  · rintro ⟨S,hc,hs⟩
    exact (card_le_card (fun i hi => hs i (mem_filter.mp hi).2)).trans hc
  · exact fun h => ⟨_,h,fun i hi => mem_filter.mpr ⟨mem_univ _,hi⟩⟩

lemma avg_swap (p : I → ℝ) (q : J → ℝ) (F : I → J → ℝ) :
    avg p (vals F q) = avg q (vals (fun j i => F i j) p) := by
  simp only [avg, vals, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma attained [Nonempty I] (v : I → ℝ) : ∃ V, (∃ i, v i = V) ∧ ∀ i, v i ≤ V := by
  obtain ⟨i,_,hi⟩ := exists_max_image univ v univ_nonempty
  exact ⟨v i, ⟨i,rfl⟩,fun j => hi j (mem_univ _)⟩

lemma heavy [Nonempty I] {p : I → ℝ} (hp : p ∈ distSet I) :
    ∃ i, 1 ≤ Fintype.card I * p i ∧ ∀ j, p j ≤ p i := by
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := attained p
  refine ⟨i, ?_, hi⟩
  have he := sum_le_sum (s := univ) (fun j _ => hi j)
  rwa [hp.2, sum_const, card_univ, nsmul_eq_mul] at he

lemma rare [Nonempty I] {p : I → ℝ} (hp : p ∈ distSet I) :
    ∃ i, Fintype.card I * p i ≤ 1 := by
  obtain ⟨i,_,hi⟩ := exists_min_image univ p univ_nonempty
  refine ⟨i, ?_⟩
  have he := sum_le_sum hi
  rwa [hp.2, sum_const, card_univ, nsmul_eq_mul] at he

namespace Blocks

def mass (p : I × J → ℝ) (i : I) := ∑ j, p (i,j)

lemma mass_dist {p : I × J → ℝ} (hp : p ∈ distSet (I × J)) : mass p ∈ distSet I := by
  refine ⟨fun i => sum_nonneg (fun _ _ => hp.1 _),?_⟩
  simpa only [Fintype.sum_prod_type, mass] using hp.2

omit [Fintype I] in
lemma mass_small {p : I × J → ℝ} {k : ℕ} (hs : Small k p) : Small k (mass p) := by
  classical
  obtain ⟨S,hc,hs⟩ := hs
  refine ⟨S.image Prod.fst, card_image_le.trans hc,?_⟩
  intro i hi
  by_contra hn
  apply hi.not_ge
  apply sum_nonpos
  intro j _
  exact le_of_not_gt fun h => hn (mem_image.mpr ⟨(i,j),hs _ h,rfl⟩)

structure Split (p : I × J → ℝ) (a : I → ℝ) (u : I → J → ℝ) : Prop where
  outer : a ∈ distSet I
  inner : ∀ i, u i ∈ distSet J
  eq : ∀ i j, p (i,j) = a i * u i j

theorem factor [Nonempty J] {p : I × J → ℝ} (hp : p ∈ distSet (I × J)) :
    ∃ a : I → ℝ, ∃ u : I → J → ℝ, Split p a u := by
  classical
  let a := mass p
  have ha := mass_dist hp
  have each (i : I) : ∃ v : J → ℝ, v ∈ distSet J ∧ ∀ j, p (i,j) = a i * v j := by
    rcases (ha.1 i).eq_or_lt with h | h
    · obtain ⟨j⟩ := ‹Nonempty J›
      refine ⟨_,point_mem j,?_⟩
      intro r
      rw [show a i = 0 from h.symm, zero_mul]
      exact le_antisymm ((single_le_sum (f := fun j => p (i,j))
        (fun _ _ => hp.1 _) (mem_univ _)).trans_eq h.symm) (hp.1 _)
    · change 0 < a i at h
      refine ⟨fun j => p (i,j)/a i, ⟨fun j => div_nonneg (hp.1 _) h.le, ?_⟩, ?_⟩
      · rw [← sum_div]
        exact div_self h.ne'
      · exact fun _ => (mul_div_cancel₀ _ h.ne').symm
  choose v hv using each
  exact ⟨a,v,ha,fun i => (hv i).1,fun i => (hv i).2⟩

variable {p : I × J → ℝ} {a : I → ℝ} {u : I → J → ℝ}

lemma Split.avg_eq (hp : Split p a u) (f : I × J → ℝ) :
    avg p f = ∑ i, a i * avg (u i) (fun j => f (i,j)) := by
  simp only [avg, Fintype.sum_prod_type, hp.eq, mul_assoc, mul_sum]

lemma Split.local_eq [DecidableEq I] (hp : Split p a u) (i : I) (f : J → ℝ) :
    avg p (fun x => if i = x.1 then f x.2 else 0) = a i * avg (u i) f := by
  rw [hp.avg_eq, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj, avg]
  · simp

lemma Split.small (hp : Split p a u) {i : I} (hi : 0 < a i) {k : ℕ}
    (hs : Small k p) : Small k (u i) := by
  rw [small_iff] at hs ⊢
  refine le_trans (card_le_card_of_injOn (Prod.mk i) ?_ ?_) hs
  · intro j hj
    exact mem_filter.mpr ⟨mem_univ _, by rw [hp.eq]; exact mul_pos hi (mem_filter.mp hj).2⟩
  · exact fun _ _ _ _ h => (Prod.mk.inj h).2

lemma Split.card_eq (hp : Split p a u) (ha : ∀ i, 0 < a i) :
    suppSize p = ∑ i, suppSize (u i) := by
  simp only [suppSize, card_filter, Fintype.sum_prod_type, hp.eq, mul_pos_iff_of_pos_left (ha _)]

end Blocks
end Lemmata.RelativeNash
