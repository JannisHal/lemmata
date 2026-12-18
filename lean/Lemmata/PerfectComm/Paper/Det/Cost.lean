module

public import Lemmata.PerfectComm.Paper.Det.Merge
public import Lemmata.PerfectComm.Paper.Cost

@[expose] public section

/-! The additional price of all anchor names, including the geometric
sum over the recursion tree. -/
namespace Lemmata.PerfectComm.Paper.Det
open Schedule
variable {L J d u i : ℕ}

def cost (u : ℕ) : ℕ → ℕ
  | 0 => initialCost u
  | i+1 => 2*cost u i + price (listSize u) (2^i) (progress u i) (width u)
      (sparsity (progress u (i+1)) (width u))

def total (L J d u : ℕ) :=
  cost u d + (2*listSize u*(L+2) + (initialCost (3*J) + 2*listSize (3*J)*(3*J+2)))

lemma k_small {t b : ℕ} (ht : 14 ≤ t) (hb : b ≤ 2*t) : k t b ≤ 2^t := by
  have hh (n : ℕ) (hn : 14 ≤ n) : 4*n+7 ≤ 2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ]; omega
  exact le_trans (by unfold k intermediate; omega) (hh t ht)

section
variable (h : Profile L J d u)
include h

lemma sample_scale (hi : i ≤ d) : J ≤ 2*progress u i := by
  have := h.u_low
  have := h.progress_low hi
  omega

lemma k_scale (hi : i ≤ d) : k (progress u i) (width u) ≤ 2^(progress u i) :=
  k_small (h.u_pos.trans (h.progress_low hi)) (h.b_high.trans (sample_scale h hi))

lemma large_L : J ≤ L := by
  have le : 4 ≤ 2^d := by have := h.room; have := h.large; omega
  have := (Nat.mul_le_mul_left J le).trans h.scale
  omega

lemma progress_le (hi : i ≤ d) : progress u i ≤ 4*L := by
  have hu : u*2^d ≤ 4*L := by linarith only [h.u_precise,h.scale]
  have up : progress u i ≤ u*2^i := by
    induction i with
    | zero => simp [progress]
    | succ i ih =>
      rw [progress,pow_succ,← mul_assoc]
      exact (Nat.sub_le ..).trans ((Nat.mul_le_mul_left 2 (ih (by omega))).trans_eq (mul_comm ..))
  exact up.trans ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi)).trans hu)

lemma k_bound (hi : i ≤ d) : k (progress u i) (width u) ≤ 10*L := by
  have := progress_le h hi
  have := h.large
  have := large_L h
  have := h.b_high
  unfold k intermediate
  omega

lemma ell_bound (lj : L < 2^J) (hi : i ≤ d) :
    ell (2^i) (progress u i) (width u) ≤ 2*2^i+3*J := by
  have small : k (progress u i) (width u)+1 ≤ 2^(J+4) := by
    rw [pow_add]
    have := k_bound h hi
    omega
  rw [ell,Nat.clog_le_iff_le_pow (by decide : 1 < 2),capacity]
  have pos : 1 ≤ (2:ℕ)^(2*2^i+width u+10) := Nat.one_le_pow _ _ (by decide)
  apply (show _ ≤ (k (progress u i) (width u)+1)*2^(2*2^i+width u+10) by
    rw [add_mul,one_mul]; omega).trans
  apply (Nat.mul_le_mul_right _ small).trans
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by have := h.b_high; have := h.large; omega)

lemma extra (lj : L < 2^J) (hi : i ≤ d) :
    cost u i + 8*(listSize u)^2*(3*J) ≤
      Schedule.cost u i + 8*(listSize u)^2 * 2^i * (i+3*J) := by
  induction i with
  | zero => simp [cost,Schedule.cost]
  | succ i ih =>
    have prev := Nat.le_of_succ_le hi
    have le := Nat.mul_le_mul_left (8*(listSize u)^2) (ell_bound h lj prev)
    rw [cost,Schedule.cost,price,pow_succ 2 i]
    unfold indexBits k
    linarith only [ih prev,le]

/-- The extra slack also pays for the tree-to-formulation conversion. -/
theorem total_tight (lj : L < 2^J) : total L J d u ≤ (2^27+2^18)*L*J^2 := by
  have size : listSize u ≤ 1024*J := Nat.mul_le_mul_left _ h.u_high
  have le : 8*(listSize u)^2 * 2^d * (d+3*J) ≤ 2^27*L*J^2 := by
    calc
      _ ≤ 8*(1024*J)^2 * 2^d * (4*J) := by gcongr; have := h.dhi; omega
      _ = 2^25*J^2*(J*2^d) := by ring
      _ ≤ 2^25*J^2*(4*L) := Nat.mul_le_mul_left _ h.scale
      _ = _ := by ring
  have old := h.bits
  unfold Schedule.total at old
  unfold total
  linarith only [old,extra h lj le_rfl,le,Nat.zero_le (8*(listSize u)^2*(3*J)),Nat.zero_le (L*J^2)]

theorem total_le (lj : L < 2^J) : total L J d u ≤ 2^28*L*J^2 :=
  (total_tight h lj).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

end
end Lemmata.PerfectComm.Paper.Det
