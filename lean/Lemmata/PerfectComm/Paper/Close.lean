module

public import Lemmata.PerfectComm.Paper.OldBase

@[expose] public section

/-! The second moment argument for close neighbors in Appendix C, using
integer counts on the positions of each of the two lists. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Old
open Finset Classical
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots)
variable {α : Type} {G : SimpleGraph α} {U X : Finset α}
  {l : Logbook α} {f : Bool} {h m a : ℕ}

def together (f : Bool) (x y : α) : Logbook α → ℕ
  | [] => 0
  | (g,T)::l => (if f = g ∧ x ∈ T ∧ y ∈ T then 1 else 0) + together f x y l

def Close (f : Bool) (l : Logbook α) (m a : ℕ) (x y : α) :=
  m ≤ 2*a^2*together f x y l

lemma together_self (f : Bool) (l : Logbook α) (x : α) : together f x x l = hits f x l := by
  induction l with
  | nil => rfl
  | cons i l ih => cases i; simp [together,hits,ih]

lemma together_swap (f : Bool) (l : Logbook α) (x y : α) :
    together f x y l = together f y x l := by
  induction l with
  | nil => rfl
  | cons i l ih => cases i; simp [together,ih,and_comm]

private lemma cauchy_step (a H u P : ℕ) (h : H^2 ≤ u*P) :
    (a+H)^2 ≤ (1+u)*(a^2+P) := by
  have aux : 2*a*H ≤ u*a^2+P := by
    apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    nlinarith only [Nat.mul_le_mul_left (4*a^2) h,two_mul_le_add_sq (u*a^2) P]
  nlinarith only [h,aux]

lemma second_moment (f : Bool) (l : Logbook α) (X : Finset α) :
    (∑ x ∈ X, hits f x l)^2 ≤ slots f l * ∑ x ∈ X, ∑ y ∈ X, together f x y l := by
  induction l with
  | nil => simp [hits,slots]
  | cons i l ih =>
    obtain ⟨g,T⟩ := i
    by_cases who : f = g
    · have eq (x y : α) :
          (if x ∈ T ∧ y ∈ T then 1 else 0) =
          (if x ∈ T then 1 else 0) * (if y ∈ T then 1 else 0) := by
        by_cases hx : x ∈ T <;> simp [hx]
      simp only [hits,together,slots,who,true_and,ite_true,eq,sum_add_distrib,
        ← mul_sum,← sum_mul]
      simpa only [sq,who] using cauchy_step (∑ x ∈ X, if x ∈ T then 1 else 0) _ _ _ ih
    · simpa only [hits,together,slots,who,false_and,ite_false,zero_add] using ih

private lemma count_pairs
    (far : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ Close f l m a x y) :
    2*a^2 * (∑ x ∈ X, ∑ y ∈ X, together f x y l) ≤
      2*a^2 * (∑ x ∈ X, hits f x l) + X.card^2*m := by
  have row (x) (hx : x ∈ X) :
      2*a^2 * (∑ y ∈ X, together f x y l) ≤ 2*a^2*hits f x l + X.card*m := by
    have le (y) (hy : y ∈ X) :
        2*a^2*together f x y l ≤ (if x = y then 2*a^2*hits f x l else 0)+m := by
      by_cases eq : x = y
      · subst y; simp [together_self]
      · simp only [ite_eq_right eq,zero_add]
        exact (lt_of_not_ge (far x hx y hy eq)).le
    simpa only [← mul_sum,sum_add_distrib,sum_ite_eq,ite_eq_left hx,sum_const,smul_eq_mul]
      using sum_le_sum le
  have h := sum_le_sum row
  simpa only [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,sq,mul_assoc] using h

private lemma packing {u p b : ℕ} (pm : 0 < m)
    (low : b*m ≤ a*u) (mom : u^2 ≤ m*p) (high : 2*a^2*p ≤ 2*a^2*u + b^2*m) :
    b ≤ 2*a := by
  by_cases zero : b = 0
  · simp [zero]
  have pb := Nat.pos_of_ne_zero zero
  have pos := (Nat.mul_pos pb pm).trans_le low
  have pa : 0 < a := Nat.pos_of_mul_pos_right pos
  have pu : 0 < u := Nat.pos_of_mul_pos_left pos
  have sq : (b*m)^2 ≤ (a*u)^2 := Nat.pow_le_pow_left low _
  have bound : a^2*u^2 ≤ a^2*u*(2*m) := by
    nlinarith only [sq,Nat.mul_le_mul_left m high,Nat.mul_le_mul_left (2*a^2) mom]
  have cap : u ≤ 2*m := Nat.le_of_mul_le_mul_left
    (by simpa only [mul_assoc,show u^2 = u*u by ring] using bound) (by positivity : 0 < a^2*u)
  apply Nat.le_of_mul_le_mul_right _ pm
  exact low.trans ((Nat.mul_le_mul_left _ cap).trans_eq (by ring))

/-- If every point occurs in at least m/a positions and no distinct pair
meets the closeness threshold m/(2a²), the set has at most 2a members. -/
theorem packing_bound (pm : 0 < m) (len : slots f l ≤ m)
    (many : ∀ x ∈ X, m ≤ a*hits f x l)
    (far : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ Close f l m a x y) :
    X.card ≤ 2*a := by
  apply packing pm _ ((second_moment f l X).trans (Nat.mul_le_mul_right _ len))
    (count_pairs far)
  simpa only [sum_const,smul_eq_mul,← mul_sum] using sum_le_sum many

end Lemmata.PerfectComm.Paper.Old
