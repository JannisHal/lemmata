module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Approx
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

/-! Frobenius pairing, order and trace estimates over the reals. -/
variable {R : Type} [Fintype R]

def pair (S T : Mat R) := ∑ i, ∑ j, S i j * T i j

lemma pair_comm (S T : Mat R) : pair S T = pair T S := by simp [pair,mul_comm]
lemma pair_sub (S T U : Mat R) : pair (S-T) U = pair S U - pair T U := by
  simp [pair,sub_mul,sum_sub_distrib]
lemma pair_add (S T U : Mat R) : pair (S+T) U = pair S U + pair T U := by
  simp [pair,add_mul,sum_add_distrib]
lemma pair_smul (t : ℝ) (S T : Mat R) : pair (t • S) T = t * pair S T := by
  simp [pair,mul_sum,mul_assoc]
lemma pair_self_nn (S : Mat R) : 0 ≤ pair S S :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_self_nonneg _

lemma pair_self (S : Mat R) : pair S S = ∑ i, ∑ j, (S i j)^2 := by simp [pair,sq]

lemma pair_cs (S T : Mat R) : pair S T ^ 2 ≤ pair S S * pair T T := by
  have hh := sum_mul_sq_le_sq_mul_sq (univ : Finset (R × R))
    (fun ij => S ij.1 ij.2) (fun ij => T ij.1 ij.2)
  simpa only [Fintype.sum_prod_type,pair,sq] using hh

lemma pair_outer (S : Mat R) (v : Vec R) : pair S (vecMulVec v v) = quad S v := by
  simp only [pair,vecMulVec_apply,quad,mulVec,dotProduct,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma pair_rank_one (v : Vec R) : pair (vecMulVec v v) (vecMulVec v v) = norm2 v ^ 2 := by
  rw [sq (norm2 v),norm2_sum,sum_mul]
  simp only [pair_self,vecMulVec_apply,mul_pow,mul_sum]

lemma quad_pair (S : Mat R) (v : Vec R) : |quad S v| ≤ norm2 v * √(pair S S) := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg (norm2_nn _) (Real.sqrt_nonneg _))
    (by decide : 2 ≠ 0)).mp
  rw [sq_abs,mul_pow,Real.sq_sqrt (pair_self_nn _),mul_comm]
  have hh := pair_cs S (vecMulVec v v)
  rwa [pair_outer,pair_rank_one] at hh

variable {S T : Mat R}

lemma pair_trace (S : Mat R) (hT : T.IsHermitian) : pair S T = (S*T).trace := by
  have he (i j) : T j i = T i j := by simpa using hT.apply i j
  simp only [pair,trace,diag_apply,Matrix.mul_apply]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [he i j]

lemma pair_nn (hS : S.PosSemidef) (hT : T.PosSemidef) : 0 ≤ pair S T := by
  classical
  obtain ⟨B,hB,hb⟩ := has_root hT
  rw [pair_trace _ hT.isHermitian,← hb,← Matrix.mul_assoc,Matrix.trace_mul_cycle]
  have hh := hS.mul_mul_conjTranspose_same B
  rw [hB.isHermitian.eq] at hh
  exact hh.trace_nonneg

lemma pair_trace_sq (hS : S.PosSemidef) : pair S S ≤ S.trace^2 := by
  classical
  obtain ⟨B,hB,hb⟩ := has_root hS
  have he (i j : R) : S i j = ∑ k, B i k * B j k := by
    have hh : B*Bᵀ = S := by rw [sym hB.isHermitian,hb]
    rw [← hh]
    rfl
  have h (i j) : S i j ^ 2 ≤ S i i * S j j := by
    rw [he,he,he]
    simpa only [sq] using sum_mul_sq_le_sq_mul_sq univ (B i) (B j)
  rw [pair_self,trace,sq,sum_mul]
  simp only [mul_sum,diag_apply]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => h i j

variable [DecidableEq R]

def positivePart (S : Mat R) : Mat R := S⁺
def negativePart (S : Mat R) : Mat R := S⁻

lemma positive_pos (S : Mat R) : (positivePart S).PosSemidef :=
  (CFC.posPart_nonneg S).posSemidef

lemma negative_pos (S : Mat R) : (negativePart S).PosSemidef :=
  (CFC.negPart_nonneg S).posSemidef

lemma split (h : S.IsHermitian) : positivePart S - negativePart S = S :=
  CFC.posPart_sub_negPart _ h.isSelfAdjoint

lemma pair_cancel (S : Mat R) : pair (positivePart S) (negativePart S) = 0 := by
  rw [pair_trace _ (negative_pos S).isHermitian,positivePart,negativePart,
    CFC.posPart_mul_negPart,trace_zero]

lemma pair_negative (h : S.IsHermitian) :
    pair S (negativePart S) = -pair (negativePart S) (negativePart S) := by
  calc
    _ = pair (positivePart S - negativePart S) (negativePart S) := by rw [split h]
    _ = _ := by rw [pair_sub,pair_cancel,zero_sub]

lemma pair_positive (h : S.IsHermitian) :
    pair (positivePart S) (positivePart S) ≤ pair S S := by
  have ha : pair S (positivePart S) = pair (positivePart S) (positivePart S) := by
    calc
      _ = pair (positivePart S - negativePart S) (positivePart S) := by rw [split h]
      _ = _ := by rw [pair_sub,pair_comm (negativePart S),pair_cancel,sub_zero]
  have hb : pair S S = pair (positivePart S - negativePart S) S := by rw [split h]
  rw [hb,pair_sub,pair_comm _ S,pair_comm (negativePart S),ha,pair_negative h]
  linarith [pair_self_nn (negativePart S)]

end FixedHost.Rank.PSD
