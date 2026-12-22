module

public import Lemmata.TspBounds.Hamilton.Volume

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Closing a free stack. Two pairs of layers correct an arbitrary even
set of list parities. Two more pairs guarantee that every list changes
state at least once. Only the sets of Z positions need to be prescribed. -/

noncomputable section
namespace Hamilton
open Finset TspCount FixedHost
open FixedHost.Rank (Cube)
open scoped BigOperators
variable {l n : ℕ}

def turn (σ : Shuffle n) (v : Lane n) := decide ((σ.symm v).2 ≠ 2)

def count (ω : Stack l n) (v : Lane n) := ∑ i, (turn (ω i) v).toNat

def oddSet (ω : Stack l n) := univ.filter fun v => count ω v % 2 = 1

lemma step_count (σ : Shuffle n) : ∑ v, (turn σ v).toNat = 2*n := by
  rw [← Equiv.sum_comp σ]
  simp [turn,Fintype.sum_prod_type,Fin.sum_univ_three,mul_comm]

lemma even_count (ω : Stack l n) : Even (oddSet ω).card := by
  let f (v : Lane n) := count ω v
  have he : ∑ v, f v = l*(2*n) := by
    unfold f count
    rw [sum_comm]
    simp [step_count]
  have h : (oddSet ω).card = ∑ v, f v % 2 := by
    rw [oddSet,card_filter]
    refine sum_congr rfl fun v _ => ?_
    unfold f
    split <;> omega
  have ha : (∑ v, f v) = (∑ v, f v % 2) + 2 * ∑ v, f v / 2 := by
    rw [mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun v _ => (Nat.mod_add_div (f v) 2).symm
  rw [show l*(2*n)=2*(l*n) by ring] at he
  rw [Nat.even_iff]
  omega

def area (c : Fin 3) : Finset (Lane n) := univ.filter fun v => v.2 = c

lemma area_card (c : Fin 3) : (area (n := n) c).card = n := by
  rw [area,card_filter,Fintype.sum_prod_type]
  simp

lemma prescribe (S : Finset (Lane n)) (hs : S.card = n) :
    ∃ σ : Shuffle n, ∀ v, turn σ v = decide (v ∉ S) := by
  let indicator (A : Finset (Lane n)) := fun v => decide (v ∈ A)
  have he (A : Finset (Lane n)) : ones (indicator A) = A.card := by simp [ones,indicator]
  obtain ⟨σ,hσ⟩ := transitive (indicator S) (indicator (area 2)) (by rw [he,he,hs,area_card])
  refine ⟨σ.symm,?_⟩
  intro v
  have h := congrFun hσ v
  simp [indicator,area] at h
  simp [turn,h]

lemma pair_sets (S : Finset (Lane n)) (he : Even S.card) (hs : S.card ≤ 2*n) :
    ∃ A B : Finset (Lane n), A.card = n ∧ B.card = n ∧
      ∀ v, ((decide (v ∉ A)) ^^ (decide (v ∉ B))) = decide (v ∈ S) := by
  obtain ⟨k,hk⟩ := he
  obtain ⟨X,hX,hx⟩ := exists_subset_card_eq (show k ≤ S.card by omega)
  have hc : n-k ≤ Sᶜ.card := by
    rw [card_compl]
    simp only [Lane,Fintype.card_prod,Fintype.card_fin]
    omega
  obtain ⟨P,hP,hp⟩ := exists_subset_card_eq hc
  have hd : Disjoint S P := disjoint_left.mpr fun _ hl hr => (mem_compl.mp (hP hr)) hl
  refine ⟨X ∪ P,(S \ X) ∪ P,?_,?_,?_⟩
  · rw [card_union_of_disjoint (hd.mono_left hX)]; omega
  · rw [card_union_of_disjoint (hd.mono_left sdiff_subset),card_sdiff_of_subset hX]
    omega
  · intro v
    by_cases h : v ∈ S
    · have h' : v ∉ P := disjoint_left.mp hd h
      by_cases hv : v ∈ X <;> simp [hv,h,h']
    · have h' : v ∉ X := fun hv => h (hX hv)
      simp [h,h']

lemma pair_turns (S : Finset (Lane n)) (he : Even S.card) (hs : S.card ≤ 2*n) :
    ∃ a b : Shuffle n, ∀ v, (turn a v ^^ turn b v) = decide (v ∈ S) := by
  obtain ⟨A,B,hA,hB,h⟩ := pair_sets S he hs
  obtain ⟨a,ha⟩ := prescribe A hA
  obtain ⟨b,hb⟩ := prescribe B hB
  exact ⟨a,b,fun v => by rw [ha,hb,h]⟩

lemma four_turns (S : Finset (Lane n)) (he : Even S.card) :
    ∃ a b c d : Shuffle n, ∀ v, ((turn a v ^^ turn b v) ^^ (turn c v ^^ turn d v)) =
      decide (v ∈ S) := by
  have hu := card_le_univ S
  simp only [Lane,Fintype.card_prod,Fintype.card_fin] at hu
  obtain ⟨X,hX,hx⟩ := exists_subset_card_eq (min_le_left S.card (2*n))
  have hy : (S \ X).card = S.card - X.card := card_sdiff_of_subset hX
  rw [Nat.even_iff] at he
  obtain ⟨a,b,hab⟩ := pair_turns X (by rw [Nat.even_iff]; omega) (by omega)
  obtain ⟨c,d,hcd⟩ := pair_turns (S \ X) (by rw [Nat.even_iff]; omega) (by omega)
  refine ⟨a,b,c,d,fun v => ?_⟩
  rw [hab,hcd]
  by_cases hv : v ∈ X
  · simp [hv,hX hv]
  · simp [hv]

structure Closes (ω : Stack l n) (τ : Stack tails n) : Prop where
  wrap : ∀ v, (count ω v + count τ v) % 2 = 0
  changes : ∀ v, ∃ i, turn (τ i) v = true

lemma closes (ω : Stack l n) : ∃ τ : Stack tails n, Closes ω τ := by
  obtain ⟨a,b,c,d,h⟩ := four_turns (oddSet ω) (even_count ω)
  obtain ⟨p,hp⟩ := prescribe (area (n := n) 0) (area_card 0)
  obtain ⟨q,hq⟩ := prescribe (area (n := n) 1) (area_card 1)
  let τ : Stack 8 n := ![p,p,q,q,a,b,c,d]
  refine ⟨τ,fun v => ?_,fun v => ?_⟩
  · have hh : count τ v = (turn p v).toNat + ((turn p v).toNat +
        ((turn q v).toNat + ((turn q v).toNat + ((turn a v).toNat + ((turn b v).toNat +
          ((turn c v).toNat + (turn d v).toNat)))))) := by
      simp [count,τ,Fin.sum_univ_succ]
    change (count ω v + count (l := 8) τ v) % 2 = 0
    rw [hh]
    have hv := h v
    simp only [oddSet,mem_filter,mem_univ,true_and] at hv
    generalize turn a v = A, turn b v = B, turn c v = C, turn d v = D at hv ⊢
    cases A <;> cases B <;> cases C <;> cases D <;> simp at hv ⊢ <;> omega
  · by_cases hv : v.2 = 0
    · refine ⟨(2 : Fin 8),show turn q v = true from ?_⟩
      simp [hq,area,hv]
    · refine ⟨(0 : Fin 8),show turn p v = true from ?_⟩
      simp [hp,area,hv]

end Hamilton
