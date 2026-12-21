module

public import Lemmata.RLModelMismatch.Proof.SampledSarsa
public import Lemmata.RLModelMismatch.Proof.Independent

@[expose] public section

namespace Lemmata.RLModelMismatch.SparseClock
open Filter
open scoped Topology
open SarsaExample (model exactModel table zeroOffsets)
noncomputable section

/-- The next scheduled visit to the costly action: 4, 8, 16, ... . -/
def deadline : ℕ → ℕ
  | 0 => 4
  | n+1 => if n = deadline n then 2 * deadline n else deadline n

def action (n : ℕ) := decide (n = deadline n)

private lemma bounds (n) : 4 ≤ deadline n ∧ n ≤ deadline n := by
  induction n with
  | zero => norm_num [deadline]
  | succ n ih => rw [deadline]; split <;> omega

private lemma frequent (a : Bool) (N : ℕ) : ∃ n ≥ N, action n = a := by
  cases a with
  | false =>
    by_cases h : N = deadline N
    · have h₀ := bounds N
      refine ⟨N+1, N.le_succ, ?_⟩
      rw [action, decide_eq_false_iff_not, deadline]
      split <;> omega
    · exact ⟨N,le_rfl,by simp [action,h]⟩
  | true =>
    by_contra! h
    have he (n) (hn : N ≤ n) : deadline n = deadline N := by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ n hn ih =>
        have hne : n ≠ deadline n := by simpa [action] using h n hn
        rw [deadline]; split
        · contradiction
        · exact ih
    have hb := (bounds N).2
    exact h _ hb (by simp [action, he _ hb])

/-- A global clock, in contrast to the local `visitStep` schedule. -/
def run : ℕ → QTable Unit Bool
  | 0 => 0
  | n+1 => fun i => if action n = i.2 then
      (model (1/2) (by norm_num) (by norm_num)).sampleUpdate zeroOffsets (1 / (n + 1 : ℝ)) (run n) i ()
    else run n i

private lemma invariant (n) : run n ((),false) = 0 ∧ 0 ≤ run n ((),true) ∧
    run n ((),true) + 2 / (deadline n : ℝ) ≤ 1/2 := by
  induction n with
  | zero => norm_num [run,deadline]
  | succ n ih =>
    have hg : greedyValues (run n) = 0 := by
      funext s
      refine le_antisymm ((greedyValues_le _ _ false).trans ih.1.le) ?_
      obtain ⟨a,ha⟩ := exists_greedy_action (run n) s
      rw [← ha, Pi.zero_apply]
      cases a
      · exact ih.1.ge
      · exact ih.2.1
    have hz (i) : (zeroOffsets i).support 0 = 0 := by
      obtain ⟨_,_,he⟩ := (zeroOffsets i).exists_support 0
      simp [he,rowDot]
    have hp : (0 : ℝ) < deadline n := by exact_mod_cast (show 0 < deadline n by have := bounds n; omega)
    have ha : 1 / (n + 1 : ℝ) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; simp
    by_cases h : n = deadline n
    · have ht : 1 / (n + 1 : ℝ) ≤ 1 / (deadline n : ℝ) :=
        one_div_le_one_div_of_le hp (by rw [← h]; simp)
      have he : 2 / (2 * (deadline n : ℝ)) = 1 / (deadline n : ℝ) := by field_simp
      have hnext : deadline (n+1) = 2 * deadline n := by rw [deadline]; split <;> omega
      have hact : action n = true := decide_eq_true h
      simp only [run, hact, Bool.true_eq_false, ite_false, ite_true, hnext,
        Simulator.sampleUpdate, Simulator.sampleTarget, Simulator.cost, hz, hg, Pi.zero_apply, model,
        mul_zero, add_zero, mul_one, Nat.cast_mul, Nat.cast_ofNat]
      refine ⟨ih.1, add_nonneg (mul_nonneg (sub_nonneg.mpr ha) ih.2.1) (by positivity), ?_⟩
      rw [he]
      linarith only [ih.2.2, ht, mul_nonneg (by positivity : 0 ≤ 1 / (n + 1 : ℝ)) ih.2.1,
        show 2 / (deadline n : ℝ) = 2 * (1 / (deadline n : ℝ)) by ring]
    · simpa [run, action, h, deadline, Simulator.sampleUpdate, Simulator.sampleTarget,
        hz, hg, model, ih.1] using ih.2

/-- Global Robbins–Monro steps and infinitely many visits together are not
sufficient: the costly entry never even reaches half its optimal value. -/
theorem global_failure : (
    let C := exactModel (1/2) (by norm_num) (by norm_num)
    C.beta = 0 ∧ C.robustQ = table 0 ∧ RobbinsMonro (fun n => 1 / (n + 1 : ℝ)) ∧
    (∀ a N, ∃ n ≥ N, action n = a) ∧ (∀ n, run n ((),true) ≤ 1/2) ∧
    ¬ Tendsto run atTop (𝓝 C.robustQ)) := by
  intro C
  have hq : C.robustQ = table 0 := by
    symm
    apply C.true_q_contracting.fixedPoint_unique
    exact (SarsaExample.shifted_fixed_point (d := 1/2) (by norm_num) (by norm_num) zero_lt_one).1
  have hb (n) : run n ((),true) ≤ 1/2 := (le_add_of_nonneg_right (by positivity)).trans (invariant n).2.2
  refine ⟨C.beta_zero_iff.mpr (fun _ => rfl),hq,RobbinsMonro.harmonic,frequent,hb,?_⟩
  intro h
  rw [hq] at h
  have hl := le_of_tendsto (tendsto_pi_nhds.mp h ((),true)) (Eventually.of_forall hb)
  norm_num [table] at hl

end
end Lemmata.RLModelMismatch.SparseClock
