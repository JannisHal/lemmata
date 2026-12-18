module

public import Lemmata.PerfectComm.Paper.Stage

@[expose] public section

/-! The two weight floors used in the paper. We keep the original units
of mass everywhere so zero-weight vertices require no special convention. -/

noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {α : Type} {G : SimpleGraph α} {U V D : Finset α} {w : α → ℝ}
  {a t e k : ℕ} {l : Logbook α}

def weight (w : α → ℝ) (a k : ℕ) (l : Logbook α) (x : α) :=
  max (damp w a l x) (w x / (2:ℝ)^k)

lemma weight_nn (nn : NN w) (a k : ℕ) (l : Logbook α) : NN (weight w a k l) :=
  fun x => (damp_nn nn _ _ x).trans (le_max_left ..)

lemma weight_upper (nn : NN w) (a k : ℕ) (l : Logbook α) (V : Finset α) :
    Weighted.mass (weight w a k l) V ≤ Weighted.mass w V :=
  sum_le_sum fun x _ => max_le (damp_le nn ..)
    (div_le_self (nn x) (one_le_pow₀ (by norm_num)))

lemma weight_lower (w : α → ℝ) (a k : ℕ) (l : Logbook α) (V : Finset α) :
    Weighted.mass w V / 2^k ≤ Weighted.mass (weight w a k l) V := by
  unfold Weighted.mass
  rw [sum_div]
  exact sum_le_sum fun _ _ => le_max_right ..

lemma damp_weight (w : α → ℝ) (a k : ℕ) (l : Logbook α) (V : Finset α) :
    Weighted.mass (damp w a l) V ≤ Weighted.mass (weight w a k l) V :=
  sum_le_sum fun _ _ => le_max_left ..

@[simp] lemma weight_nil (nn : NN w) (a k : ℕ) : weight w a k [] = w := by
  ext x
  simp only [weight,damp_nil]
  exact max_eq_left (div_le_self (nn x) (one_le_pow₀ (by norm_num)))

lemma weight_gain (nn : NN w) (sub : U ⊆ V) (left : Weighted.mass (damp w a l) U ≤ Weighted.mass w V / 2^t) :
    Weighted.mass (weight w a (t+2) l) U ≤ 5*Weighted.mass w V / (4*2^t) := by
  have cmp : Weighted.mass (weight w a (t+2) l) U ≤ Weighted.mass (damp w a l) U + Weighted.mass w U / 2^(t+2) := by
    unfold Weighted.mass
    rw [sum_div,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    exact max_le (le_add_of_nonneg_right (div_nonneg (nn x) (by positivity)))
      (le_add_of_nonneg_left (damp_nn nn _ _ x))
  apply cmp.trans ((add_le_add left (div_le_div_of_nonneg_right (nn.mono sub)
    (by positivity))).trans_eq ?_)
  rw [pow_add]
  field_simp
  ring

lemma sparse_original {p q : ℝ} (low : Sparse G (weight w a k l) U p)
    (le : p ≤ q / 2^k) : Sparse G w U q := by
  intro x hx
  exact (div_le_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^k)).mp
    ((weight_lower w a k l _).trans ((low x hx).trans le))

lemma weight_half (nn : NN w) (sub : D ⊆ U) (l : Logbook α) (k : ℕ) (f : Bool) :
    Weighted.mass (weight w 1 k ((f,D)::l)) U ≤
      Weighted.mass (weight w 1 k l) U - Weighted.mass (weight w 1 k l) D / 2 + Weighted.mass w U / 2^k := by
  let z := weight w 1 k l
  have eq := damp_half z [] f sub
  rw [damp_nil] at eq
  rw [← eq]
  unfold Weighted.mass
  rw [sum_div,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  refine max_le ?_ (le_add_of_nonneg_left (damp_nn (weight_nn nn _ _ _) _ _ x))
  apply le_add_of_le_of_nonneg _ (div_nonneg (nn x) (by positivity))
  rw [show (f,D)::l = [(f,D)] ++ l from rfl,damp_append]
  exact div_le_div_of_nonneg_right (le_max_left ..) (by positivity)

end Lemmata.PerfectComm.Paper
