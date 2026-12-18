module

public import Lemmata.PerfectComm.Deterministic.Both

@[expose] public section

/-! Passing between an arbitrary nonnegative weight and the probability
on the active vertices. Two independent floors of the demands cost at
most two old incidences in the discount exponent. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots demand)
open Lemmata.PerfectComm (Perfect)

variable {α : Type} {G : SimpleGraph α} {l r : Logbook α} {f : Bool}
  {U X V : Finset α} {w : α → ℝ} {a e i t u : ℕ} {p q : ℝ} {c : Plan}

def unit (w : α → ℝ) (V : Finset α) (x : α) := if x ∈ V then w x / Weighted.mass w V else 0

theorem unit_nn (nn : NN w) (V : Finset α) : NN (unit w V) := by
  intro x
  unfold unit
  split
  · exact div_nonneg (nn x) (nn.pos V)
  · exact le_rfl

theorem unit_mass (w : α → ℝ) (sub : U ⊆ V) :
    Weighted.mass (unit w V) U = Weighted.mass w U / Weighted.mass w V := by
  unfold Weighted.mass
  rw [sum_div]
  exact sum_congr rfl fun x hx => ite_eq_left (sub hx)

theorem unit_prob [Fintype α] (nn : NN w) (pos : 0 < Weighted.mass w V) : Prob (unit w V) := by
  refine ⟨unit_nn nn V,?_⟩
  simp only [unit,sum_ite_mem,univ_inter,← sum_div]
  exact div_self pos.ne'

theorem unit_log (nn : NN w) (pos : 0 < Weighted.mass w V)
    (log : Logged G w (Weighted.mass w V / 2^e) l) :
    Logged G (unit w V) (1 / 2^e) l := by
  intro f T hm x hx
  let D := nbr (color G f) T x
  have cmp : Weighted.mass (unit w V) D ≤ Weighted.mass w D / Weighted.mass w V := by
    unfold Weighted.mass
    rw [sum_div]
    refine sum_le_sum fun y _ => ?_
    unfold unit
    split
    · exact le_rfl
    · exact div_nonneg (nn y) pos.le
  exact cmp.trans ((div_le_div_of_nonneg_right (log f T hm x hx) pos.le).trans_eq (by field_simp))

theorem ununit_log (pos : 0 < Weighted.mass w V)
    (log : Logged G (unit w V) (1 / 2^e) l) (inside : ∀ b S, (b,S) ∈ l → S ⊆ V) :
    Logged G w (Weighted.mass w V / 2^e) l := by
  intro f T hm x hx
  have ub := log f T hm x hx
  rw [deg,unit_mass w ((nbr_sub ..).trans (inside _ _ hm)),div_le_iff₀ pos] at ub
  exact ub.trans_eq (by ring)

theorem unit_damp (w : α → ℝ) (uv : U ⊆ V) (l : Logbook α) (a : ℕ) :
    Weighted.mass (damp (unit w V) a l) U = Weighted.mass (damp w a l) U / Weighted.mass w V := by
  unfold Weighted.mass
  rw [sum_div]
  apply sum_congr rfl
  intro x hx
  simp only [damp,unit,ite_eq_left (uv hx),div_div,Weighted.mass]
  ring

theorem amount_damp (w : α → ℝ) (U : Finset α) (l : Logbook α) (a : ℕ) :
    amount w (1/2^a) U (freq l) = Weighted.mass (damp w a l) U := by
  simp only [amount,Weighted.mass,damp,one_div_pow,← pow_mul,mul_one_div]

theorem rounding (nn : NN w) (a : ℕ) (l : Logbook α) (U : Finset α) :
    amount w (1/2^(2*a)) U (Plan.need l) ≤ 2^(2*a) * Weighted.mass (damp w a l) U := by
  unfold amount Weighted.mass
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  have small : freq l x ≤ 2 + 2 * Plan.need l x := by
    unfold freq Plan.need demand
    omega
  have le : a * freq l x ≤ 2*a + 2*a*Plan.need l x :=
    (Nat.mul_le_mul_left a small).trans_eq (by ring)
  simp only [damp,one_div_pow,← pow_mul,mul_one_div]
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm ((2:ℝ)^(2*a)) (w x),mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) le) (nn x)

theorem residual_bound (nn : NN w) (pos : 0 < Weighted.mass w V)
    (xv : X ⊆ V) (ux : U ⊆ X) (old : Weighted.mass (damp w a l) X ≤ Weighted.mass w V / 2^(2*t))
    (charge : amount (unit w V) (1/2^(2*a)) U (freq r) ≤
      2 * amount (unit w V) (1/2^(2*a)) X (Plan.need l) + 3*p)
    (err : p ≤ 1 / 2^(2*t)) (goal : u+2*a+3 ≤ 2*t) :
    Weighted.mass (damp w (2*a) r) U ≤ Weighted.mass w V / 2^u := by
  have old' : Weighted.mass (damp (unit w V) a l) X ≤ 1 / 2^(2*t) := by
    rw [unit_damp w xv]
    exact (div_le_div_of_nonneg_right old pos.le).trans_eq (by field_simp)
  have bd := (rounding (unit_nn nn V) a l X).trans
    (mul_le_mul_of_nonneg_left old' (by positivity))
  rw [amount_damp,unit_damp w (ux.trans xv)] at charge
  have cap : 2 * (2:ℝ)^(2*a) * (1/2^(2*t)) + 3*(1/2^(2*t)) ≤ 1/2^u := by
    rw [← add_mul,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    have big : (1:ℝ) ≤ 2^(2*a) := one_le_pow₀ (by norm_num)
    have allow := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) goal
    rw [pow_add,pow_add] at allow
    linarith only [allow,show 0 ≤ (2:ℝ)^u by positivity,mul_le_mul_of_nonneg_left big (by positivity : 0 ≤ (2:ℝ)^u)]
  have out := charge.trans ((add_le_add (mul_le_mul_of_nonneg_left bd (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left err (by norm_num : (0:ℝ) ≤ 3))).trans (by rw [← mul_assoc]))
  exact ((div_le_iff₀ pos).mp (out.trans cap)).trans_eq (by ring)

end Lemmata.PerfectComm.StabGen
