module

public import Lemmata.TspBounds.Weighted.Constraints

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A short twist test cannot mask a large set of row equations.
Count the selected rows layer by layer. The six phases in each block
communicate through paired slots, and a single crosses to the next block. -/
noncomputable section
namespace TspWeighted
open Finset TspCount FixedHost.Rank
variable {l n : ℕ}

def width (S : Finset (Row l n)) (t : Level l) :=
  ∑ i, if (t,i) ∈ S then 1 else 0

def load (S : Finset (Row l n)) (w : Wiring l n) (j : Fin l) (c : Color) (a : Phase) :=
  ∑ i, if site w (((c,i),j),a) ∈ S then 1 else 0

lemma load_eq (S : Finset (Row l n)) (w : Wiring l n) (j : Fin l) (c : Color) (a : Phase) :
    load S w j c a = width S (j,alloc c a) :=
  Equiv.sum_comp (w c (j,alloc c a)) (fun i => if ((j,alloc c a),i) ∈ S then 1 else 0)

lemma width_sum (S : Finset (Row l n)) : (∑ t, width S t) = S.card := by
  have hh : (∑ r : Row l n, if r ∈ S then 1 else 0) = S.card := by simp
  rw [Fintype.sum_prod_type] at hh
  exact hh

lemma errors {K : Type} [DecidableEq K] (B : Finset K)
    (f : Fin n → K) (hi : Function.Injective f) :
    (∑ i, if f i ∈ B then 1 else 0) ≤ B.card := by
  let T := univ.filter (fun i => f i ∈ B)
  have he : T.image f ⊆ B := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
    exact (mem_filter.mp hi).2
  rw [sum_boole]
  exact (card_image_of_injective T hi).symm.le.trans (card_le_card he)

variable {A : Finset (Switch l n)} {S : Finset (Row l n)} {w : Wiring l n}

lemma EqualSigns.step (h : EqualSigns w A S) (j : Fin l) (c : Color) (a : Bool) :
    width S (j,alloc c (a,2)) ≤ width S (j,alloc c (a,1)) + (affected A).card := by
  rw [← load_eq S w,← load_eq S w]
  let f (i : Fin n) : Key l n := .inr (((c,i),j),a)
  have hi : Function.Injective f := by intro i k; simp [f]
  refine le_trans ?_ (Nat.add_le_add_left (errors (affected A) f hi) _)
  rw [load,load,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hk : f i ∈ affected A
  · rw [ite_eq_left hk]; split <;> omega
  · simp only [ite_eq_right hk,← h.pair ((c,i),j) a hk,add_zero,le_refl]

lemma EqualSigns.block (h : EqualSigns w A S) (j : Fin l) (q : Phase) :
    width S (j,q) ≤ width S (j,false,0) + 5*(affected A).card := by
  let m := (affected A).card
  let v (a : Bool) (k : Fin 3) := width S (j,a,k)
  have h₁ : v false 1 ≤ v false 0 + m := h.step j 2 false
  have h₂ : v false 2 ≤ v false 1 + m := h.step j 0 false
  have h₃ : v true 0 ≤ v false 2 + m := h.step j 1 false
  have h₄ : v true 1 ≤ v true 0 + m := h.step j 2 true
  have h₅ : v true 2 ≤ v true 1 + m := h.step j 0 true
  obtain ⟨a,k⟩ := q
  change v a k ≤ v false 0 + 5*m
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  cases a <;> rcases hk with rfl|rfl|rfl <;> omega

lemma EqualSigns.start (h : EqualSigns w A S) (j : Fin l) (hj : j.val = 0) :
    width S (j,false,0) ≤ (affected A).card := by
  change width S (j,alloc 0 (false,0)) ≤ _
  rw [← load_eq S w]
  let f (i : Fin n) : Key l n := .inl ((0,i),j.castSucc)
  refine le_trans ?_ (errors (affected A) f (by intro i k; simp [f]))
  apply sum_le_sum
  intro i _
  by_cases hk : f i ∈ affected A
  · rw [ite_eq_left hk]; split <;> omega
  · simp [h.initial (0,i) j hj hk]

lemma EqualSigns.across (h : EqualSigns w A S) (i j : Fin l) (hj : j.val = i.val + 1) :
    width S (j,false,0) ≤ width S (i,true,0) + (affected A).card := by
  change width S (j,alloc 0 (false,0)) ≤ width S (i,alloc 0 (true,0)) + _
  rw [← load_eq S w,← load_eq S w]
  let f (k : Fin n) : Key l n := .inl ((0,k),j.castSucc)
  refine le_trans ?_ (Nat.add_le_add_left (errors (affected A) f (by intro a b; simp [f])) _)
  rw [load,load,← sum_add_distrib]
  apply sum_le_sum
  intro k _
  by_cases hk : f k ∈ affected A
  · rw [ite_eq_left hk]; split <;> omega
  · simp only [ite_eq_right hk,← h.next (0,k) i j hj hk,add_zero,le_refl]

def loss (l : ℕ) := 72*l*l

lemma EqualSigns.size (h : EqualSigns w A S) : S.card ≤ loss l * A.card := by
  let m := (affected A).card
  have bound (j : Fin l) : width S (j,false,0) ≤ (6*j.val+1)*m := by
    obtain ⟨j,hj⟩ := j
    induction j with
    | zero => simpa [m] using h.start ⟨0,hj⟩ rfl
    | succ j ih =>
      let i : Fin l := ⟨j,by omega⟩
      have ha := h.across i ⟨j+1,hj⟩ rfl
      have hb := h.block i (true,0)
      calc
        _ ≤ width S (i,false,0) + 5*m + m := ha.trans (Nat.add_le_add_right hb _)
        _ ≤ (6*j+1)*m + 5*m + m := Nat.add_le_add_right (Nat.add_le_add_right (ih i.isLt) _) _
        _ = _ := by simp; ring
  have ht (t : Level l) : width S t ≤ 6*l*(2*A.card) := by
    obtain ⟨j,q⟩ := t
    calc
      _ ≤ (6*j.val+1)*m + 5*m := (h.block j q).trans (Nat.add_le_add_right (bound j) _)
      _ = (6*j.val+6)*m := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) (affected_card _)
  rw [← width_sum]
  exact (sum_le_sum (s := univ) (fun t _ => ht t)).trans_eq (by
    rw [sum_const,card_univ,level_card,smul_eq_mul,loss]; ring)

end TspWeighted
