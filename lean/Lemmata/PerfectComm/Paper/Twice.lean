module

public import Lemmata.PerfectComm.Paper.Floors

@[expose] public section

/-! Two invocations of a stage, with the first reserve out of play.
The second invocation receives the floor at exponent t+2. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Merge
open Finset Classical
open StabGen (Tree Checked)
open Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots slot_append append_log)
variable {α : Type} {G : SimpleGraph α} {U X V Z : Finset α} {w : α → ℝ}
  {l s : Logbook α} {m a t e r b : ℕ} {run : Routine α}

def eta (W : ℝ) (e : ℕ) := 5*W/2^e
def twiceLimit (W : ℝ) (t : ℕ) := 5*W / (4*2^(2*t))

structure Combined (G : SimpleGraph α) (w : α → ℝ) (V : Finset α)
    (m a t e r : ℕ) (Z : Finset α) (ρ : Report α) : Prop where
  subset : Z ⊆ V
  held : ρ.1 ⊆ Z
  size : ρ.1.card ≤ 2*r
  len : ∀ f, slots f ρ.2 ≤ 2*m
  log : Logged G w (eta (Weighted.mass w V) e) ρ.2
  total : Weighted.mass (damp w a ρ.2) (Z \ ρ.1) ≤ twiceLimit (Weighted.mass w V) t

def twice (a t : ℕ) (run : Routine α) : Routine α := fun V w =>
  (run V w).bind fun Z ρ =>
    protect ρ.1 (run (Z \ ρ.1) (weight w a (t+2) ρ.2)) fun X σ =>
      .done (X ∪ ρ.1) (ρ.1 ∪ σ.1,σ.2 ++ ρ.2)

lemma transfer_log (gain : Weighted.mass (weight w a (t+2) l) U ≤ 5*Weighted.mass w V / (4*2^t))
    (ok : Logged G (weight w a (t+2) l) (Weighted.mass (weight w a (t+2) l) U / 2^e) s) :
    Logged G w (eta (Weighted.mass w V) e) s := by
  intro f T hm
  apply sparse_original (ok f T hm)
  apply (div_le_div_of_nonneg_right gain (by positivity : 0 ≤ (2:ℝ)^e)).trans_eq
  unfold eta
  rw [pow_add]
  field_simp
  ring

lemma transfer_total
    (gain : Weighted.mass (weight w a (t+2) l) U ≤ 5*Weighted.mass w V / (4*2^t))
    (total : Weighted.mass (damp (weight w a (t+2) l) a s) X ≤ Weighted.mass (weight w a (t+2) l) U / 2^t) :
    Weighted.mass (damp w a (s ++ l)) X ≤ twiceLimit (Weighted.mass w V) t := by
  rw [damp_append]
  apply le_trans _ (total.trans ((div_le_div_of_nonneg_right gain (by positivity)).trans_eq ?_))
  · apply sum_le_sum
    intro x _
    exact div_le_div_of_nonneg_right (le_max_left ..) (by positivity)
  · unfold twiceLimit
    rw [two_mul t,pow_add]
    field_simp

lemma twice_ok (go : Stage G m a t e r b run) (nn : NN w) (V : Finset α) :
    Checked G V (2*b) (twice a t run V w) (Combined G w V m a t e r) := by
  unfold twice
  rw [two_mul]
  apply (go V w nn).bind
  intro Z zv ρ first
  have split : (Z \ ρ.1) ∪ ρ.1 = Z := sdiff_union_of_subset first.held
  have sub : Z \ ρ.1 ⊆ V := sdiff_subset.trans zv
  have gain := weight_gain nn sub first.active.total
  have prev := first.active.log.mono (show Weighted.mass w V / 2^e ≤ eta (Weighted.mass w V) e by
    unfold eta
    exact div_le_div_of_nonneg_right (by linarith [nn.pos V]) (by positivity))
  conv => arg 2; rw [← split] -- restore the protected reserve around the second call
  apply protect_ok (go _ _ (weight_nn nn a (t+2) ρ.2)) (c:=0) le_rfl
  intro X xu σ second
  apply Checked.done
  have sub' : X ∪ ρ.1 ⊆ Z := union_subset (xu.trans sdiff_subset) first.held
  refine ⟨sub'.trans zv,union_subset subset_union_right (second.held.trans subset_union_left),
    (card_union_le ..).trans ((Nat.add_le_add first.size second.size).trans_eq (two_mul _).symm),
    ?_,append_log (transfer_log gain second.active.log) prev,?_⟩
  · intro f
    rw [slot_append,two_mul]
    exact Nat.add_le_add (second.active.len f) (first.active.len f)
  · apply le_trans _ (transfer_total gain second.active.total)
    apply (damp_nn nn _ _).mono
    intro x hx
    simp only [mem_sdiff,mem_union] at hx ⊢
    tauto

end Lemmata.PerfectComm.Paper.Merge
