module

public import Mathlib.Analysis.Normed.Module.Basic
public import Lemmata.RLModelMismatch.Proof.DriftLimit
public import Lemmata.RLModelMismatch.Proof.Policy

@[expose] public section

namespace Lemmata.RLModelMismatch
open Function Filter
open scoped Topology
noncomputable section

/-- A finite family of later-time state laws with nonnegative trace weights divided by
an initial positive weight. The initial (current-state) coefficient is therefore one. -/
structure ForwardTail (S : Type*) [Fintype S] where
  length : ℕ
  weight : Fin length → ℝ
  nonneg : ∀ t, 0 ≤ weight t
  law : Fin length → S → StateValues S
  prob : ∀ t i, IsProbabilityRow (law t i)

namespace ForwardTail
variable {S : Type*} [Fintype S] (Z : ForwardTail S)

def mass : ℝ := ∑ t, Z.weight t

def applyTail (x : StateValues S) : StateValues S :=
  fun i => ∑ t, Z.weight t * rowDot (Z.law t i) x

/-- The expected normalized forward update for residual map `T - id`. -/
def step (T : StateValues S → StateValues S) (x : StateValues S) : StateValues S :=
  T x + Z.applyTail (T x - x)

lemma mass_nonneg : 0 ≤ Z.mass := Finset.sum_nonneg fun _ _ => Z.nonneg _

lemma tail_lipschitz (x y : StateValues S) :
    ‖Z.applyTail x - Z.applyTail y‖ ≤ Z.mass * ‖x - y‖ := by
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg Z.mass_nonneg (norm_nonneg _))).mpr
  intro i
  rw [Pi.sub_apply, applyTail, applyTail, ← Finset.sum_sub_distrib, Real.norm_eq_abs, mass,
    Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply Finset.sum_le_sum
  intro t _
  rw [← mul_sub, ← rowDot_sub_right, abs_mul, abs_of_nonneg (Z.nonneg t)]
  apply mul_le_mul_of_nonneg_left _ (Z.nonneg t)
  simpa only [rowL1_eq_one (Z.prob t i), one_mul] using abs_rowDot_le (Z.law t i) (x - y)

theorem step_lipschitz {T : StateValues S → StateValues S} {k : ℝ}
    (hl : ∀ x y, ‖T x - T y‖ ≤ k * ‖x - y‖) (x y : StateValues S) :
    ‖Z.step T x - Z.step T y‖ ≤ (k + (1 + k) * Z.mass) * ‖x - y‖ := by
  rw [step, step, add_sub_add_comm]
  have he : ‖(T x - x) - (T y - y)‖ ≤ (1 + k) * ‖x - y‖ := by
    rw [sub_sub_sub_comm]
    exact (norm_sub_le ..).trans (by linarith only [hl x y])
  apply (norm_add_le ..).trans
  have ht := (Z.tail_lipschitz (T x - x) (T y - y)).trans
    (mul_le_mul_of_nonneg_left he Z.mass_nonneg)
  exact (add_le_add (hl x y) ht).trans_eq (by ring)

/-- Every Bellman fixed point remains fixed under any such normalized tail. -/
lemma step_fixed {T : StateValues S → StateValues S} {v : StateValues S} (hv : IsFixedPt T v) :
    IsFixedPt (Z.step T) v := by
  funext i
  simp [step, hv.eq, applyTail, rowDot]

end ForwardTail

export Lemmata.RL (relaxed_contraction_limit)

namespace Uncertainty
variable {S A : Type*} [Fintype S] [Fintype A] {M : Simulator S A} (C : Uncertainty M)

lemma proxy_policy_lipschitz (π : S → A) {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (x y : StateValues S) :
    ‖M.bellmanPolicy C.proxyOffsets π x - M.bellmanPolicy C.proxyOffsets π y‖ ≤
      M.discount * (1 + β) * ‖x - y‖ :=
  M.bellmanPolicy_lipschitz C.proxyOffsets (by positivity)
    (fun i _ h => (C.trueOffsets i).translate_proxy_mass (C.proxyOffsets i) (M.nominal i)
      (C.true_prob i) (hnear i) h) π x y

/-- Once a proxy contraction modulus is established, the bias involves only
one application of the mismatch estimate at the true policy value. -/
lemma proxy_policy_solution (π : S → A) {β k : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (hk : 0 ≤ k) (hk₁ : k < 1) (hl : ∀ x y, ‖M.bellmanPolicy C.proxyOffsets π x -
      M.bellmanPolicy C.proxyOffsets π y‖ ≤ k * ‖x-y‖) : (
    let T := M.bellmanPolicy C.proxyOffsets π
    ∃ v, IsFixedPt T v ∧ (∀ w, IsFixedPt T w → w = v) ∧
      ‖v-C.policyValue π‖ ≤ M.discount*β*‖C.policyValue π‖/(1-k)) := by
  intro T
  have hc : ContractingWith (⟨k, hk⟩ : NNReal) T := by
    refine ⟨hk₁, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact hl x y
  let v := hc.fixedPoint T
  have hv : IsFixedPt T v := hc.fixedPoint_isFixedPt
  refine ⟨v,hv,fun _ hw => hc.fixedPoint_unique hw,?_⟩
  rw [← dist_eq_norm, dist_comm]
  apply (hc.dist_le_of_fixedPoint _ hv).trans
  apply (div_le_div_iff_of_pos_right (sub_pos.mpr hk₁)).mpr
  rw [dist_comm, dist_eq_norm]
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (mul_nonneg M.discount_nonneg hβ) (norm_nonneg _))).mpr
  intro i
  let u := C.policyValue π
  have he : T u i - u i = M.discount * ((C.proxyOffsets (i, π i)).support u -
      (C.trueOffsets (i, π i)).support u) := by
    have ht' : M.bellmanPolicy C.trueOffsets π u i = u i := congrFun (C.policyValue_fixed π).eq i
    unfold T
    nth_rw 1 [← ht']
    simp only [Simulator.bellmanPolicy, Simulator.bellmanRows_apply]
    ring
  obtain ⟨hl', hu⟩ := (C.trueOffsets (i, π i)).support_gap _ (C.true_subset_proxy _) (hnear _) u
  rw [Pi.sub_apply, Real.norm_eq_abs, he, abs_of_nonneg (mul_nonneg M.discount_nonneg hl'), mul_assoc]
  exact mul_le_mul_of_nonneg_left hu M.discount_nonneg

/-- A scale-invariant sufficient condition for finite forward mean updates. The
limit is the one-step proxy fixed point, so trace length does not enter the bias. -/
theorem forward_mean_limit (π : S → A) (Z : ForwardTail S) {β : ℝ}
    (hβ : 0 ≤ β) (hnear : C.MismatchBound β)
    (hsmall : M.discount * (1 + β) + (1 + M.discount * (1 + β)) * Z.mass < 1) : (
    let T := M.bellmanPolicy C.proxyOffsets π
    ∃ v, IsFixedPt T v ∧ IsFixedPt (Z.step T) v ∧
      ‖v - C.policyValue π‖ ≤ M.discount * β * ‖C.policyValue π‖ / (1 - M.discount * (1 + β)) ∧
      ∀ (x : ℕ → StateValues S) (a : ℕ → ℝ), (∀ n, 0 ≤ a n) → (∀ n, a n ≤ 1) →
        Tendsto (fun n => ∑ i ∈ Finset.range n, a i) atTop atTop →
        (∀ n, x (n + 1) = (1 - a n) • x n + a n • Z.step T (x n)) →
        Tendsto x atTop (𝓝 v)) := by
  let k := M.discount * (1 + β)
  have hk : 0 ≤ k := mul_nonneg M.discount_nonneg (by positivity)
  have ht := mul_nonneg (add_nonneg zero_le_one hk) Z.mass_nonneg
  have hk₁ : k < 1 := lt_of_le_of_lt (le_add_of_nonneg_right ht) hsmall
  have hl := C.proxy_policy_lipschitz π hβ hnear
  obtain ⟨v,hv,_,he⟩ := C.proxy_policy_solution π hβ hnear hk hk₁ hl
  exact ⟨v, hv, Z.step_fixed hv, he, relaxed_contraction_limit (add_nonneg hk ht) hsmall
    (Z.step_lipschitz hl) (Z.step_fixed hv)⟩

end Uncertainty
end
end Lemmata.RLModelMismatch
