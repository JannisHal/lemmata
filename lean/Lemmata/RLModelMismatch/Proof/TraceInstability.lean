module

public import Lemmata.RLModelMismatch.Proof.TraceParity

@[expose] public section

namespace Lemmata.RLModelMismatch.ExactTrace
open Lemmata.RL Filter Function
open scoped Topology
noncomputable section

/-- In the region where zero is the worst successor, `z` is the change in `y`
per unit step. The two quantities evolve autonomously in that region. -/
def z (x : Table) := 5 + (625*x 0-770*x 1+91*x 2)/847

def energy (x : Table) := z x ^ 2 - 10/121*y x*z x + 5/77*y x ^ 2

lemma positive (restart : Bool) (n : ℕ) : 0 < energy (run restart n) := by
  let x := run restart n
  have hy : 0 < y x ^ 2 := sq_pos_of_ne_zero (transverse restart n)
  change 0 < energy x
  unfold energy
  linarith only [hy,sq_nonneg (z x-5/121*y x)]

/-- Local exact expansion, not a linearization with a neglected remainder. -/
theorem expansion (restart : Bool) (n : ℕ) (h : ‖run restart n-v‖ < 1/2) :
    energy (run restart (n+1)) = (1 + 10/121*a n + 5/77*a n^2)*energy (run restart n) := by
  let x := run restart n
  have hb (i) : |x i-v i| < 1/2 := lt_of_le_of_lt (norm_le_pi_norm (x-v) i) h
  have hm (i) : max (x 0) (x i) = x 0 := by
    apply max_eq_left
    by_cases hi : i = 0
    · subst i; exact le_rfl
    · have h₀ := (abs_lt.mp (hb 0)).1
      have h₁ := (abs_lt.mp (hb i)).2
      simp only [v,hi,ite_false,ite_true] at h₀ h₁
      linarith
  have he (i) : run restart (n+1) i = x i + a n * g x i := update restart n i
  have hy : y (run restart (n+1)) = y x + a n * z x := by
    norm_num [y,z,he,g,δ,d,point,hm]; ring
  have hz : z (run restart (n+1)) = z x + a n * (10/121*z x - 5/77*y x) := by
    norm_num [y,z,he,g,δ,d,point,hm]; ring
  change _ = _ * energy x
  rw [energy,hy,hz,energy]; ring

private lemma grow (f : ℕ → ℝ) {c : ℝ} (hc : 0 < c)
    (h : ∀ᶠ n in atTop, f n + c*a n ≤ f (n+1)) : Tendsto f atTop atTop := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let s := fun n => ∑ i ∈ Finset.range n, a i
  have hb (n) (hn : N ≤ n) : f N + c*s n - c*s N ≤ f n := by
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [show s (n+1) = s n + a n from Finset.sum_range_succ ..]
      linarith only [ih,hN n hn]
  apply tendsto_atTop.2
  intro B
  have ht : Tendsto (fun n => c*s n) atTop atTop := steps.1.divergent.const_mul_atTop hc
  filter_upwards [eventually_ge_atTop N,ht.eventually (eventually_ge_atTop (B-f N+c*s N))] with n hn hm
  linarith only [hm,hb n hn]

/-- The distance exceeds any smaller tolerance infinitely often, even though
all three states receive a unit of fresh eligibility on every episode. -/
theorem separation (restart : Bool) : ∃ᶠ n in atTop, 1/2 ≤ ‖run restart n-C.policyValue π‖ := by
  rw [data.2.1]
  by_contra hn
  have hl : ∀ᶠ n in atTop, ‖run restart n-v‖ < 1/2 := by simpa [not_frequently] using hn
  obtain ⟨N,hN⟩ := eventually_atTop.1 hl
  let E := fun n => energy (run restart n)
  have he (n) (hn : N ≤ n) : E n + (10/121)*E n*a n ≤ E (n+1) := by
    unfold E; rw [expansion _ _ (hN n hn)]
    linarith only [mul_nonneg (sq_nonneg (a n)) (positive restart n).le]
  have hm (n) (hn : N ≤ n) : E N ≤ E n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have hp : 0 < E n := positive restart n
      have ha := (steps.2 n).1
      exact ih.trans ((le_add_of_nonneg_right (by positivity)).trans (he n hn))
  have hdiv : Tendsto E atTop atTop := by
    apply grow E (mul_pos (by norm_num : (0:ℝ) < 10/121) (positive restart N))
    filter_upwards [eventually_ge_atTop N] with n hn
    exact (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hm n hn) (by norm_num)) (steps.1.nonneg _))).trans (he n hn)
  have hc : Continuous energy := by unfold energy y z; fun_prop
  obtain ⟨B,hB⟩ := (isCompact_closedBall v (1/2)).bddAbove_image hc.continuousOn
  obtain ⟨n,hs,hb⟩ := (hl.and (hdiv.eventually (eventually_gt_atTop B))).exists
  exact hb.not_ge (hB ⟨_,Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hs.le),rfl⟩)

/-- Continuity and a nonsummable clock force any possible limit to have zero
mean increment, hence to be the unique one-step solution. -/
private lemma only_limit (restart : Bool) (w : Table) (hw : Tendsto (run restart) atTop (𝓝 w)) :
    w = C.policyValue π := by
  have hg (i) : g w i = 0 := by
    by_contra h
    let b := g w i
    have hb : 0 < b*b := mul_self_pos.mpr h
    have hc : Continuous (fun x => b * g x i) := by
      unfold g; split_ifs <;> unfold δ <;> fun_prop
    have ht := (hc.tendsto w).comp hw
    have hd : Tendsto (fun n => b*run restart n i) atTop atTop := by
      apply grow _ (half_pos hb)
      filter_upwards [ht.eventually_const_le (half_lt_self hb)] with n hn
      change b*b/2 ≤ b * g (run restart n) i at hn
      rw [update]
      linarith only [mul_le_mul_of_nonneg_right hn (steps.1.nonneg n)]
    exact not_tendsto_nhds_of_tendsto_atTop hd _ ((tendsto_pi_nhds.mp hw i).const_mul b)
  have h₀ := hg 0
  have h₁ := hg 1
  have h₂ := hg 2
  norm_num [g,d] at h₀ h₁ h₂
  apply (C.true_policy_contracting π).fixedPoint_unique
  funext i; rw [bellman]
  fin_cases i <;> norm_num <;> linarith

/-- Both geometric trace rules fail at zero mismatch, not just at a loose proxy.
The actual deterministic recursion from zero has no limit at all. -/
theorem failure (restart : Bool) : RobbinsMonro a ∧ C.beta = 0 ∧ R.covers ∧
    (∀ i, (trace restart).mass i = 1) ∧
    (∀ ρ : ℝ, model.discount*(1+ρ*C.beta) < 1) ∧
    ¬ ∃ w, Tendsto (run restart) atTop (𝓝 w) := by
  refine ⟨steps.1,data.1,data.2.2.1,?_,data.2.2.2.2.2.2.1,?_⟩
  · intro i
    simp only [Episode.mass,Episode.additions,rowDot,trace,Rollout.geometric,R,Finset.sum_range_succ]
    fin_cases i <;> norm_num [Rollout.addVisit,path]
  · rintro ⟨w,hw⟩
    rw [only_limit restart w hw] at hw
    have ht := (tendsto_iff_norm_sub_tendsto_zero.mp hw).eventually_lt_const (by norm_num : (0:ℝ) < 1/2)
    exact separation restart (ht.mono fun _ h => not_le.mpr h)

end
end Lemmata.RLModelMismatch.ExactTrace
