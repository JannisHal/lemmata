module

public import Lemmata.PerfectComm.Paper.Det.Settings

@[expose] public section

/-! Paying the mixed vertices, exceptional sets and the two uses of
the sampling estimate. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Det
open StabGen
variable {n m a t b J L e' : ℕ}

lemma light (mb : m ≤ 2^b) (t : ℕ) :
    (2*m:ℝ)*(20/2^k t b) ≤ (5/16)*(1/(2:ℝ)^(2*t)) := by
  have sm : (m:ℝ) ≤ 2^b := by exact_mod_cast mb
  calc
    _ ≤ (2*2^b:ℝ)*(20/2^k t b) := by gcongr
    _ = _ := by
      rw [show k t b = 2*t+b+7 by unfold k intermediate; omega,pow_add,pow_add]
      field_simp
      ring

lemma heavy (mb : m ≤ 2^b) (at' : 7*a ≤ t) (kt : k t b ≤ 2^t) :
    16*(m:ℝ)^2*(5/2^sparsity t b)*(capacity a t b:ℝ)^3 ≤ 1 / 2^(2*t+3) := by
  have sm : (m:ℝ) ≤ 2^b := by exact_mod_cast mb
  have ss : (capacity a t b:ℝ) ≤ 2^(t+(2*a+b+10)) := by
    rw [capacity,pow_add (2:ℝ) t]
    push_cast
    gcongr
    exact_mod_cast kt
  have bound : 80*(m:ℝ)^2*(capacity a t b:ℝ)^3 ≤
      2^(7+b*2+(t+(2*a+b+10))*3) := by
    rw [pow_add,pow_add,pow_mul 2 b,pow_mul 2 (t+(2*a+b+10))]
    gcongr
    norm_num
  have h := Params.scale_down bound (b:=2*t+3) (d:=sparsity t b) (by unfold sparsity; omega)
  exact (le_of_eq (by ring :
    16*(m:ℝ)^2*(5/2^sparsity t b)*(capacity a t b:ℝ)^3 =
    80*(m:ℝ)^2*(capacity a t b:ℝ)^3 / 2^sparsity t b)).trans h

lemma exceptions (mb : m ≤ 2^b) (at' : 7*a ≤ t) (kt : k t b ≤ 2^t) (J e' : ℕ) :
    let p := scheme m a t b J e'
    8*(m:ℝ)^2*p.p + (2*m:ℝ)*allowance p.cfg p.p ≤ 7/16*(1 / 2^(2*t)) := by
  let c : ℝ := capacity a t b
  let v : ℝ := 5/2^sparsity t b
  have one : 1 ≤ c^3 := one_le_pow₀ (by unfold c; exact_mod_cast (show 1 ≤ capacity a t b from cap_pos a t b))
  have old := mul_le_mul_of_nonneg_left one (by unfold v; positivity : 0 ≤ (m:ℝ)^2*v)
  have hi : 16*(m:ℝ)^2*v*c^3 ≤ 1/2^(2*t+3) := heavy mb at' kt
  rw [pow_add,← div_div] at hi
  change 8*(m:ℝ)^2*v + (2*m:ℝ)*(20/2^k t b + 4*m*v*c^3) ≤ _
  linarith only [light mb t,hi,old]

lemma errors (mb : m ≤ 2^b) (at' : 7*a ≤ t) (kt : k t b ≤ 2^t) (J e' : ℕ) :
    let p := scheme m a t b J e'
    error p + 8*(m:ℝ)^2*p.p ≤ (1/2)*(1 / 2^(2*t)) := by
  have h := exceptions mb at' kt J e'
  let p := scheme m a t b J e'
  have rho : p.ρ = 1/2^(2*t+8) := rfl
  change 8*(m:ℝ)^2*p.p + (2*m:ℝ)*allowance p.cfg p.p ≤ _ at h
  change 33/4*p.ρ + (2*m:ℝ)*allowance p.cfg p.p + 8*(m:ℝ)^2*p.p ≤ _
  rw [rho,pow_add,← div_div]
  linarith only [h,show 0 ≤ 1/(2:ℝ)^(2*t) by positivity]

end Lemmata.PerfectComm.Paper.Det
