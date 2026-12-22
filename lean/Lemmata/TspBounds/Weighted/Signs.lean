module

public import Lemmata.TspBounds.Weighted.Conditional

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Derivatives of the twist and row maps. At any coordinate outside
the endpoints of the twist test the product on all its slots must be one. -/
noncomputable section
namespace TspWeighted
open Finset TspCount FixedHost.Rank
variable {l n : ℕ}

def dTwist (δ : Seed l n) (j : Switch l n) :=
  δ (endpoints j).1 ^^ δ (endpoints j).2

def dCheck (w : Wiring l n) (δ : Seed l n) (r : Row l n) :=
  let f (c : Fin 3) := δ (control ((slots w).symm (r,c)))
  f 0 ^^ f 1 ^^ f 2

lemma twist_shift : ShiftLaw (twist (l := l) (n := n)) dTwist := by
  intro y δ; funext j
  simp only [twist,plus,dTwist]
  exact (by decide +kernel : ∀ a b c d e : Bool,
    (a ^^ (b ^^ d) ^^ (c ^^ e)) = (a ^^ b ^^ c ^^ (d ^^ e))) _ _ _ _ _

lemma check_shift (w : Wiring l n) : ShiftLaw (check w) (dCheck w) := by
  intro y δ; funext r
  have he (c : Fin 3) : rowBits w (plus y δ) (r,c) =
      (rowBits w y (r,c) ^^ δ (control ((slots w).symm (r,c)))) := by
    simp only [rowBits,activity,plus,Bool.xor_assoc]
    rw [Bool.xor_comm (δ _)]
  simp only [check,he,dCheck,plus]
  exact (by decide +kernel : ∀ a b c d e f : Bool,
    (a ^^ b ^^ (c ^^ d) ^^ (e ^^ f)) = (a ^^ c ^^ e ^^ (b ^^ d ^^ f))) _ _ _ _ _ _

def EqualSigns (w : Wiring l n) (A : Finset (Switch l n)) (S : Finset (Row l n)) :=
  ∀ δ, chi A (dTwist δ) = chi S (dCheck w δ)

def affected (A : Finset (Switch l n)) :=
  A.image (fun j => (endpoints j).1) ∪ A.image (fun j => (endpoints j).2)

lemma affected_card (A : Finset (Switch l n)) : (affected A).card ≤ 2*A.card := by
  rw [two_mul]
  exact (card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)

def single (k : Key l n) : Seed l n := fun i => decide (i = k)

lemma miss (A : Finset (Switch l n)) (k : Key l n) (h : k ∉ affected A) :
    chi A (dTwist (single k)) = 1 := by
  apply prod_eq_one
  intro j hj
  have h₁ : (endpoints j).1 ≠ k := fun he => h (mem_union_left _ (mem_image.mpr ⟨j,hj,he⟩))
  have h₂ : (endpoints j).2 ≠ k := fun he => h (mem_union_right _ (mem_image.mpr ⟨j,hj,he⟩))
  simp [dTwist,single,h₁,h₂,sign]

def slotSign (w : Wiring l n) (S : Finset (Row l n)) (s : Slot l n) : ℝ :=
  if site w s ∈ S then -1 else 1

lemma slots_product (w : Wiring l n) (S : Finset (Row l n)) (δ : Seed l n) :
    chi S (dCheck w δ) =
      ∏ s : Slot l n, if site w s ∈ S then sign (δ (control s)) else 1 := by
  let f (p : Port (Row l n)) :=
    if p.1 ∈ S then sign (δ (control ((slots w).symm p))) else 1
  have he (s : Slot l n) : f (slots w s) = if site w s ∈ S then sign (δ (control s)) else 1 := by
    simp only [f,Equiv.symm_apply_apply]; rfl
  simp_rw [← he]
  rw [Equiv.prod_comp (slots w) f,Fintype.prod_prod_type]
  have hs : S = univ.filter (· ∈ S) := by ext; simp
  conv => lhs; unfold chi; rw [hs,prod_filter]
  apply prod_congr rfl
  intro r _
  by_cases hr : r ∈ S <;> simp [f,hr,dCheck,sign_add,Fin.prod_univ_three,mul_assoc]

variable {w : Wiring l n} {S : Finset (Row l n)} {A : Finset (Switch l n)}

lemma EqualSigns.product (h : EqualSigns w A S) (k) (hk : k ∉ affected A) :
    (∏ s with control s = k, slotSign w S s) = 1 := by
  have he := (h (single k)).symm.trans (miss _ _ hk)
  rw [slots_product] at he
  refine Eq.trans ?_ he
  rw [prod_filter]
  refine prod_congr rfl fun s _ => ?_
  by_cases hs : control s = k <;> simp [sign,single,hs,slotSign]

lemma EqualSigns.list (h : EqualSigns w A S) (v : Name n) :
    ¬ Odd (S.filter fun r => v ∈ labels (label w) r).card := by
  let δ : Seed l n := fun k => decide (owner k = v)
  have he : chi A (dTwist δ) = 1 := by
    apply prod_eq_one
    intro j _
    simp [dTwist,δ,(endpoints_owner j).1,(endpoints_owner j).2,sign]
  have ht := (h δ).symm.trans he
  rw [slots_product] at ht
  have hh : (∏ p ∈ allAt S, if label w p = v then (-1:ℝ) else 1) = 1 := by
    rw [show allAt S = univ.filter (fun p => p.1 ∈ S) by ext; simp [allAt],
      prod_filter,← Equiv.prod_comp (slots w)]
    refine Eq.trans ?_ ht
    apply prod_congr rfl
    intro s _
    have hl : label w (slots w s) = s.1.1 :=
      congrArg (fun p => p.1.1) ((slots w).symm_apply_apply s)
    simp only [hl,δ,control_owner,sign,decide_eq_true_eq]
    rfl
  rw [← prod_filter,prod_const,marked (separate w)] at hh
  intro ho
  have hn := ho.neg_one_pow (α := ℝ)
  linarith

end TspWeighted
