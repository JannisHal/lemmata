module

public import Lemmata.TspBounds.Weighted.Switch

@[expose] public section

namespace Lemmata.TspBounds

/-! Feed the two leaf vectors into the hub matrix, then multiply these
matrices down the chain. Slot vectors have strictly positive entries. -/
noncomputable section
namespace TspWeighted
open Finset TspCount

def message (X : Phase → Vec) (a : Bool) : Vec :=
  applyM (matrix false (X (a,0)) (X (a,2))) (X (a,1))

def kernel (X : Phase → Vec) := matrix true (message X false) (message X true)

variable {X : Phase → Vec}

lemma message_pos (hx : ∀ q, UnitPair (X q)) (a i : Bool) : 0 < message X a i := by
  unfold message applyM
  refine sum_pos ?_ univ_nonempty
  intro j _
  exact mul_pos (matrix_pos false (hx (a,0)).pos (hx (a,2)).pos i j) ((hx (a,1)).pos j)

lemma message_bound (hx : ∀ q, UnitPair (X q)) (a) : sq (message X a) ≤ CL^2 := by
  have he (q) : sq (X q) = 1 := (hx q).normal
  refine (contract _ _).trans ?_
  rw [he,mul_one]
  simpa only [he,mul_one,Bool.false_eq_true,ite_false] using
    matrix_bound false (hx (a,0)).pos (hx (a,2)).pos

lemma kernel_bound (hx : ∀ q, UnitPair (X q)) : frob (kernel X) ≤ P^2 := by
  have ht := matrix_bound true (message_pos hx false) (message_pos hx true)
  calc
    _ ≤ CH^2 * sq (message X false) * sq (message X true) := ht
    _ ≤ CH^2 * CL^2 * CL^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left (message_bound hx false) (sq_nonneg _))
        (message_bound hx true) (sq_nn _) (by positivity)
    _ = _ := by unfold P; ring

variable {l : ℕ}

def product (M : Fin l → Mat) (x : Fin (l+1) → Bool) :=
  ∏ i, M i (x i.castSucc) (x i.succ)

def suffix (M : Fin l → Mat) : Vec := fun i =>
  ∑ x : Fin l → Bool, product M (Fin.cons (α := fun _ => Bool) i x)

lemma suffix_step (M : Fin (l+1) → Mat) :
    suffix M = applyM (M 0) (suffix (fun i : Fin l => M i.succ)) := by
  funext a
  rw [suffix,uncons,applyM]
  apply sum_congr rfl
  intro b _
  rw [suffix,mul_sum]
  apply sum_congr rfl
  intro x _
  rw [product,Fin.prod_univ_succ,product]
  simp only [Fin.castSucc_zero,Fin.cons_zero,Fin.cons_succ,← Fin.succ_castSucc]

lemma suffix_bound (M : Fin l → Mat) (hb : ∀ i, frob (M i) ≤ P^2) :
    sq (suffix M) ≤ 2*(P^l)^2 := by
  induction l with
  | zero => simp [sq,suffix,product]; norm_num
  | succ l ih =>
    rw [suffix_step]
    refine (contract _ _).trans ?_
    have ht := ih (fun i => M i.succ) (fun i => hb _)
    exact (mul_le_mul (hb _) ht (sq_nn _) (sq_nonneg _)).trans_eq (by rw [pow_succ P]; ring)

theorem chain_bound (M : Fin l → Mat) (hb : ∀ i, frob (M i) ≤ P^2) :
    (∑ x, product M x) ≤ 2*P^l := by
  rw [uncons]
  change ∑ a, suffix M a ≤ _
  rw [Fintype.sum_bool]
  have h := suffix_bound M hb
  unfold sq at h
  have hp := pow_pos P_pos l
  nlinarith [sq_nonneg (suffix M false - suffix M true)]

end TspWeighted
