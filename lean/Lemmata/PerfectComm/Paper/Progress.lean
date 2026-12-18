module

public import Lemmata.PerfectComm.Paper.Schedule
public import Lemmata.PerfectComm.Paper.Rounding

@[expose] public section

/-! Integer recurrences for Table 1 and the cost of the one reserve call. -/
namespace Lemmata.PerfectComm.Paper.Schedule
variable {L J d u i : ℕ}

def progress (u : ℕ) : ℕ → ℕ
  | 0 => u
  | i+1 => 2*progress u i - (2^i+1)

def reserve (m i : ℕ) := 4*m^2*(2^i-1)

lemma reserve_step (m i : ℕ) : reserve m (i+1) = 2*reserve m i + 4*m^2 := by
  have pos : 1 ≤ (2:ℕ)^i := Nat.one_le_pow _ _ (by decide)
  unfold reserve
  rw [pow_succ 2 i,show 2^i*2-1 = 2*(2^i-1)+1 by omega]
  ring

lemma width_bound (u : ℕ) : listSize u ≤ 2^width u :=
  Nat.le_pow_clog (by decide) _

/-- Twice tᵢ = (2u - 2 - i) 2ⁱ + 2, written without truncating subtraction. -/
lemma formula (room : i+2 ≤ 2*u) :
    2*progress u i + (i+2)*2^i = 2*u*2^i+2 := by
  induction i with
  | zero => simp [progress]
  | succ i ih =>
    specialize ih (by omega)
    have bound := Nat.mul_le_mul_right (2^i) room
    have le : 2^i+1 ≤ 2*progress u i := by linarith only [bound,ih]
    have eq : progress u (i+1) + (2^i+1) = 2*progress u i := Nat.sub_add_cancel le
    rw [pow_succ]
    linarith only [eq,ih]

namespace Profile
variable (h : Profile L J d u)
include h

lemma exact_step (hi : i ≤ d) :
    2*progress u i + (i+2)*2^i = 2*u*2^i+2 :=
  formula (by have := h.u_room; omega)

lemma growth (hi : i ≤ d) : 7*2^i+1 ≤ progress u i := by
  have bound := Nat.mul_le_mul_right (2^i) (show i+16 ≤ 2*u by have := h.u_room; omega)
  linarith only [bound,h.exact_step hi]

lemma step (hi : i ≤ d) : progress u (i+1)+2^i+1 = 2*progress u i := by
  have := h.growth hi
  rw [progress]
  omega

lemma mono (hi : i ≤ d) : progress u i ≤ progress u (i+1) := by
  have := h.growth hi
  have := h.step hi
  omega

lemma progress_low (hi : i ≤ d) : u ≤ progress u i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact (ih (by omega)).trans (h.mono (by omega))

lemma deep (hi : i ≤ d) :
    intermediate (progress u i) (width u) ≤ sparsity (progress u (i+1)) (width u) := by
  have := h.mono hi
  unfold intermediate sparsity
  omega

lemma enough : L+1 ≤ progress u d := by
  linarith only [h.lower,h.exact_step le_rfl]

lemma intermediate_low (hi : i ≤ d) : 40 ≤ intermediate (progress u i) (width u) := by
  have := h.progress_low hi
  have := h.u_pos
  have := h.b_low
  unfold intermediate
  omega

lemma reserve_small : reserve (listSize u) d < 2^(3*J) := by
  have size := (width_bound u).trans (Nat.pow_le_pow_right (by decide) h.b_high)
  calc
    _ ≤ 4*(2^J)^2*2^d := by unfold reserve; gcongr; exact Nat.sub_le ..
    _ = 2^(2+2*J+d) := by rw [pow_add,pow_add,mul_comm 2 J,pow_mul 2 J]; norm_num
    _ < _ := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (by have := h.dhi; omega)

lemma reserve_width : width (3*J) ≤ J := by
  rw [width,Nat.clog_le_iff_le_pow (by decide : 1 < 2),listSize]
  exact le_trans (le_of_eq (by ring : 1024*(3*J) = 3072*J)) (many_names h.large)

lemma reserve_cost :
    initialCost (3*J) + 2*listSize (3*J)*(3*J+2) ≤ 2100*listSize u*J := by
  have width := h.reserve_width
  have size : listSize (3*J) ≤ 6*listSize u := by unfold listSize; have := h.u_low; omega
  calc
    _ = listSize (3*J)*(2570+195*J+63*Paper.width (3*J)) := by
      unfold initialCost listSize
      ring
    _ ≤ 6*listSize u*(2570+195*J+63*J) := by gcongr
    _ ≤ _ := by
      have le : 6*(2570+195*J+63*J) ≤ 2100*J := by have := h.large; omega
      linarith only [Nat.mul_le_mul_left (listSize u) le]

end Profile
end Lemmata.PerfectComm.Paper.Schedule
