module

public import Lemmata.PerfectComm.Paper.Progress

@[expose] public section

/-! Summing the exact bit recurrence. Instead of dividing by m·2ⁱ at each
step, the induction keeps the geometric remainder on the left. -/
namespace Lemmata.PerfectComm.Paper.Schedule
variable {L J d u i : ℕ}

def indexBits (u i : ℕ) :=
  H (sparsity (progress u (i+1)) (width u)) (intermediate (progress u i) (width u)+2)

def cost (u : ℕ) : ℕ → ℕ
  | 0 => initialCost u
  | i+1 => 2*cost u i + 2*listSize u * indexBits u i

def total (L J d u : ℕ) :=
  cost u d + (2*listSize u*(L+2) + (initialCost (3*J) + 2*listSize (3*J)*(3*J+2)))

lemma log_bound (k : ℕ) (hk : 40 ≤ k) : 7*Nat.clog 2 (k+3) ≤ k+15 := by
  let j := Nat.clog 2 (k+3)
  by_cases small : j ≤ 7
  · change 7*j ≤ _
    omega
  have large (n : ℕ) (hn : 7 ≤ n) : 7*(n+1) ≤ 2^n := by
    induction n,hn using Nat.le_induction with
    | base => decide
    | succ n _ ih => rw [pow_succ 2 n]; omega
  have power : 2^(j-1) < k+3 := Nat.pow_lt_of_lt_clog (show j-1 < j by omega)
  have := large (j-1) (by omega)
  change 7*j ≤ _
  omega

lemma index_limit (e k : ℕ) (hk : 40 ≤ k) : H e (k+2) ≤ 7*e+4*k+24 := by
  have := log_bound k hk
  unfold H
  change 7*e + 7*Nat.clog 2 (k+3) + 3*(k+2) + 3 ≤ _
  omega

namespace Profile
variable (h : Profile L J d u)
include h

lemma index_bound (hi : i ≤ d) :
    indexBits u i ≤ 56*progress u (i+1)+8*progress u i+67*width u+324 := by
  apply (index_limit _ _ (h.intermediate_low hi)).trans
  unfold sparsity intermediate
  omega

lemma sum_levels (hi : i ≤ d) :
    cost u i + listSize u * (2^i*(30*i^2+146*i)+134*width u+776) ≤
      listSize u * 2^i * (3342+63*u+197*width u+120*i*u) := by
  induction i with
  | zero =>
    rw [cost]
    unfold initialCost listSize
    exact le_of_eq (by ring)
  | succ i ih =>
    have prev := Nat.le_of_succ_le hi
    have size := Nat.mul_le_mul_left (2*listSize u) (h.index_bound prev)
    have old := congrArg (fun x : ℕ => listSize u * x) (h.exact_step prev)
    have new := congrArg (fun x : ℕ => listSize u * x) (h.exact_step hi)
    rw [cost,pow_succ 2 i]
    rw [pow_succ 2 i] at new
    linarith only [ih prev,size,old,new]

lemma with_tests :
    total L J d u + listSize u * 2^d * (30*d^2+146*d) ≤
      listSize u * 2^d * (3351+63*u+197*width u+120*d*u) + 2*listSize u*L := by
  have space : 2100*J+4 ≤ 9*2^d := by have := h.room; have := h.large; omega
  have rem := Nat.zero_le (listSize u*(134*width u+776))
  unfold total
  linarith only [h.sum_levels le_rfl,h.reserve_cost,Nat.mul_le_mul_left (listSize u) space,rem]

lemma coarse : total L J d u ≤ listSize u * (120*J*L+48*J^2*2^d) := by
  have dj : d ≤ J := by have := h.dhi; omega
  have du := Nat.mul_le_mul_left (60*d) h.upper
  have lead := Nat.mul_le_mul_right L dj
  have sq := Nat.mul_le_mul_right (2^d) (Nat.pow_le_pow_left dj 2)
  have fine : 30*J^2+355*J+3351 ≤ 48*J^2 := by
    have b := h.large
    nlinarith
  have rest : 3351+63*u+197*width u+94*d ≤ 3351+354*J := by
    have := h.u_high
    have := h.b_high
    omega
  have account : 2^d * (3351+63*u+197*width u+120*d*u) + 2*L ≤
      120*J*L+48*J^2*2^d + 2^d * (30*d^2+146*d) := by
    linarith only [du,lead,sq,Nat.mul_le_mul_right (2^d) rest,
      Nat.mul_le_mul_right (2^d) fine,h.short]
  linarith only [h.with_tests,Nat.mul_le_mul_left (listSize u) account]

/-- After clearing denominators the interval J/4 ≤ L/2ᵈ < J/2 gives
a product of two nonnegative factors. -/
lemma endpoint : (25*L+13*(J*2^d))*(120*J*L+48*J^2*2^d) ≤
    25*2^d*(241*L*J^2) := by
  have prod := Nat.mul_le_mul_right J
    (Nat.mul_le_mul_left (J*2^d) h.scale)
  -- (4L - JD)(JD - 2L) ≥ 0, expanded without natural subtraction.
  have ab := Nat.mul_le_mul_right (J*2^d - 2*L) h.scale
  have eq := Nat.sub_add_cancel h.short.le
  have left := congrArg (fun v => J*2^d*v) eq
  have right := congrArg (fun v => 4*L*v) eq
  have interval : 8*L^2+(J*2^d)^2 ≤ 6*L*(J*2^d) := by linarith only [ab,left,right]
  linarith only [Nat.mul_le_mul_right J interval,prod,Nat.zero_le (L*J*(J*2^d))]

/-- Retain enough slack to count even the rows and columns of the
explicit tree formulation within the same exponent. -/
theorem bits_tight : total L J d u ≤ (241*1024)*L*J^2 := by
  apply h.coarse.trans
  have bound := Nat.mul_le_mul_right (120*J*L+48*J^2*2^d) h.u_precise
  have le := bound.trans h.endpoint
  unfold listSize
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 25*2^d)
  linarith only [le]

theorem bits : total L J d u ≤ 2^18*L*J^2 :=
  h.bits_tight.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))

end Profile
end Lemmata.PerfectComm.Paper.Schedule
