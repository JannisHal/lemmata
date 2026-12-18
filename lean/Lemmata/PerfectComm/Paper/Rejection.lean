module

public import Lemmata.PerfectComm.Paper.Retry
public import Lemmata.PerfectComm.Bound

@[expose] public section

/-! Generating one weighted draw from independent fair bits. Enumerate
one slot per unit of weight, padded to the next power of two. Retrying
on a padding slot recovers the exact normalized weight on every event. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Sample.Rejection
open Finset Classical Lemmata.PerfectComm.Weighted
variable {α : Type}

def total (w : α → ℕ) (V : Finset α) := ∑ x ∈ V, w x
abbrev Bits (n : ℕ) := Fin (digits n) → Bool
abbrev Slots (w : α → ℕ) (V : Finset α) :=
  (Σ x : V, Fin (w x)) ⊕ Fin (2^digits (total w V) - total w V)

def code (w : α → ℕ) (V : Finset α) : Bits (total w V) ≃ Slots w V :=
  Fintype.equivOfCardEq (by
    simp only [Bits,Slots,Fintype.card_fun,Fintype.card_bool,Fintype.card_sum,
      Fintype.card_sigma,Fintype.card_fin]
    have eq : ∑ x : V, w x = total w V := V.sum_attach w
    rw [eq]
    exact (Nat.add_sub_of_le (show total w V ≤ 2^digits (total w V) from
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le)).symm)

def accept (w : α → ℕ) (V : Finset α) (R : α → Prop) :
    List (Bits (total w V)) → Prop
  | [b] => Sum.elim (fun x => R x.1) (fun _ => False) (code w V b)
  | _ => False

def weight (w : α → ℕ) (V : Finset α) (R : α → Prop) :=
  ∑ x ∈ V, if R x then (w x : ℝ) else 0

def fair {n : ℕ} (_ : Bits n) : ℝ := 1

lemma count (w : α → ℕ) (V : Finset α) (R : α → Prop) :
    chance fair univ 1 (accept w V R) = weight w V R := by
  let f : Slots w V → ℝ := fun s =>
    if Sum.elim (fun x => R x.1) (fun _ => False) s then 1 else 0
  simp only [chance,accept,fair,one_mul]
  change ∑ b, f (code w V b) = weight w V R
  rw [Equiv.sum_comp,Fintype.sum_sum_type,Fintype.sum_sigma]
  have no (x) : f (Sum.inr x) = 0 := ite_eq_right id
  simp only [no,sum_const_zero,add_zero]
  unfold weight
  rw [← V.sum_attach]
  apply sum_congr rfl
  intro x _
  have item (y : Fin (w x)) : f (Sum.inl ⟨x,y⟩) = if R x then 1 else 0 := rfl
  simp only [item,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  split <;> simp

lemma success (w : α → ℕ) (V : Finset α) :
    chance fair univ 1 (accept w V (fun _ => True)) = total w V := by
  rw [count]
  simp [weight,total]

/-- At each retry count the actual outcome event, including all preceding
rejections. This proves the distribution of the accepted draw. -/
def outcome (w : α → ℕ) (V : Finset α) (R : α → Prop) (k : ℕ) :=
  chance fair univ (k*1+1) (fun l =>
    rejected 1 (accept w V (fun _ => True)) k (l.take (k*1)) ∧ accept w V R (l.drop (k*1))) /
    Weighted.mass (@fair (total w V)) univ ^ (k*1+1)

theorem exact_draw (w : α → ℕ) (V : Finset α) (p : 0 < total w V) :
    (let a := firstSuccess fair univ 1 (accept w V (fun _ => True))
     HasSum a 1 ∧ (∃ t ≤ (2:ℝ), HasSum (fun k : ℕ => (k+1:ℝ)*a k) t) ∧
       ∀ R, HasSum (outcome w V R) (weight w V R / (total w V:ℝ))) := by
  have eq : Weighted.mass (@fair (total w V)) univ = (2:ℝ)^digits (total w V) := by
    simp [Weighted.mass,fair,Bits]
  have pos : 0 < Weighted.mass (@fair (total w V)) univ := by rw [eq]; positivity
  have low : 1/2 * Weighted.mass (@fair (total w V)) univ ^ 1 ≤
      chance fair univ 1 (accept w V (fun _ => True)) := by
    rw [pow_one,success,eq,digits,pow_succ]
    have h : (2:ℝ) ^ Nat.log 2 (total w V) ≤ total w V := by
      exact_mod_cast Nat.pow_log_le_self 2 p.ne'
    linarith
  obtain ⟨prob,mean⟩ := retry (w:=@fair (total w V)) (fun _ => zero_le_one) pos low
  refine ⟨prob,mean,fun R => ?_⟩
  have dist := prob.mul_right (weight w V R / (total w V:ℝ))
  rw [one_mul] at dist
  convert dist using 1
  ext k
  rw [outcome,firstSuccess,blocks,blocks,success,count]
  field_simp

end Lemmata.PerfectComm.Paper.Sample.Rejection
