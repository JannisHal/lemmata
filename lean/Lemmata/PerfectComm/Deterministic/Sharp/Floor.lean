module

public import Lemmata.PerfectComm.Deterministic.Sharp.Error

@[expose] public section

/-! The second recursive call uses a floor of 2^(-t). This costs
one bit of sparsity, independently of the number of log entries. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots slot_append append_log)
open Lemmata.PerfectComm (Perfect)

variable {α : Type} {G : SimpleGraph α} {l r : Logbook α}
  {U X V : Finset α} {w : α → ℝ} {a e i t u m k b J : ℕ} {p : ℝ}

def clip (w : α → ℝ) (a t : ℕ) (l : Logbook α) (x : α) :=
  w x / (2:ℝ)^min (a*freq l x) t

theorem clip_nn (nn : NN w) (a t : ℕ) (l : Logbook α) : NN (clip w a t l) :=
  fun x => div_nonneg (nn x) (by positivity)

theorem clip_gain (nn : NN w) (sub : U ⊆ V) (left : Weighted.mass (damp w a l) U ≤ Weighted.mass w V / 2^t) :
    Weighted.mass (clip w a t l) U ≤ 2*Weighted.mass w V / 2^t := by
  have cmp : Weighted.mass (clip w a t l) U ≤ Weighted.mass (damp w a l) U + Weighted.mass w U / 2^t := by
    unfold Weighted.mass
    rw [sum_div,← sum_add_distrib]
    apply sum_le_sum
    intro x _
    unfold clip damp
    rcases min_choice (a*freq l x) t with h|h
    · rw [h]; exact le_add_of_nonneg_right (div_nonneg (nn x) (by positivity))
    · rw [h]; exact le_add_of_nonneg_left (div_nonneg (nn x) (by positivity))
  exact cmp.trans ((add_le_add left (div_le_div_of_nonneg_right
    (nn.mono sub) (by positivity))).trans_eq (by ring))

theorem clip_log (nn : NN w) (pe : 1 ≤ e)
    (gain : Weighted.mass (clip w a t l) U ≤ 2*Weighted.mass w V / 2^t)
    (log : Logged G (clip w a t l) (Weighted.mass (clip w a t l) U / 2^e) r) :
    Logged G w (Weighted.mass w V / 2^(e-1)) r := by
  intro f T hm x hx
  let D := nbr (color G f) T x
  have low : Weighted.mass w D / 2^t ≤ Weighted.mass (clip w a t l) D := by
    unfold Weighted.mass
    rw [sum_div]
    exact sum_le_sum fun y _ => div_le_div_of_nonneg_left (nn y) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (min_le_right ..))
  have raw := low.trans ((log f T hm x hx).trans (div_le_div_of_nonneg_right gain (by positivity)))
  apply (div_le_div_iff_of_pos_right (by positivity : 0 < (2:ℝ)^t)).mp
  apply raw.trans_eq
  rw [show (2:ℝ)^e = 2^(e-1)*2 by rw [← pow_succ,Nat.sub_add_cancel pe]]
  field_simp

structure Combined (G : SimpleGraph α) (w : α → ℝ) (V : Finset α)
    (m a t e : ℕ) (U : Finset α) (l : Logbook α) : Prop where
  len : ∀ f, slots f l ≤ 2*m
  log : Logged G w (Weighted.mass w V / 2^(e-1)) l
  total : Weighted.mass (damp w a l) U ≤ 2*Weighted.mass w V / 2^(2*t)

def twice (a t : ℕ) (f : Routine α) : Routine α := fun V w =>
  (f V w).bind fun U l =>
    (f U (clip w a t l)).bind fun X r => .done X (r ++ l)

theorem twice_ok {f : Routine α} (go : Implements G m a t e b f) (pe : 1 ≤ e) :
    ∀ V w, NN w → Checked G V (b+b) (twice a t f V w) (Combined G w V m a t e) := by
  intro V w nn
  apply (go V w nn).bind
  intro U sub l left
  apply (go U (clip w a t l) (clip_nn nn _ _ _)).thenDo (n:=0) le_rfl
  intro X _ r right
  have gain := clip_gain nn sub left.total
  have old := left.log.mono (div_le_div_of_nonneg_left (nn.pos V) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.sub_le e 1)))
  apply Checked.done
  refine ⟨?_,append_log (clip_log nn pe gain right.log) old,?_⟩
  · intro f
    rw [slot_append,two_mul]
    exact Nat.add_le_add (right.len f) (left.len f)
  · rw [damp_append,two_mul t,pow_add,← div_div]
    apply le_trans _ (right.total.trans (div_le_div_of_nonneg_right gain (by positivity)))
    apply sum_le_sum
    intro x _
    unfold damp clip
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_left (nn x) (by positivity)
      (pow_le_pow_right₀ (by norm_num) (min_le_left ..))) (by positivity)

end Lemmata.PerfectComm.StabGen.Sharp
