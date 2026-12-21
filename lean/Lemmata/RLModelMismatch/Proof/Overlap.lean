module

public import Lemmata.RLModelMismatch.Proof.Trace

@[expose] public section

namespace Lemmata.RLModelMismatch.Uncertainty
open Function Filter
noncomputable section

variable {S A : Type*} [Fintype S] {M : Simulator S A} (C : Uncertainty M) (π : S → A)
  {r L : ℝ}

/-- Retain a fraction `r` of each simulator transition for the next trace coefficient.
`L` bounds the absolute mass of the remaining translated proxy row. -/
def Overlap (r L : ℝ) : Prop := ∀ s, ∀ u ∈ (C.proxyOffsets (s,π s)).carrier,
    rowL1 ((1-r) • M.nominal (s,π s) + u) ≤ L

/-- In a nominal model with zero offsets one can reserve any fraction up to one. -/
theorem nominal_overlap (h : ∀ s, ∀ u ∈ (C.proxyOffsets (s,π s)).carrier, u = 0)
    (hr : r ≤ 1) : C.Overlap π r (1-r) := by
  intro s u hu
  rw [h _ _ hu,add_zero]
  simp only [rowL1,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr hr),← Finset.mul_sum]
  rw [show (∑ j, |M.nominal (s,π s) j|) = 1 from rowL1_eq_one (M.nominal_prob _),mul_one]

/-- Overlap is automatic at the mismatch-based rate when the true rows themselves
dominate `r` times the nominal row. -/
theorem overlap_of_domination {β : ℝ} (hnear : C.MismatchBound β)
    (hdom : ∀ s, ∀ u ∈ (C.trueOffsets (s,π s)).carrier, ∀ j,
      r * M.nominal (s,π s) j ≤ (M.nominal (s,π s)+u) j) : C.Overlap π r (1-r+β) := by
  intro s u hu
  obtain ⟨v,hv,hd⟩ := hnear _ _ hu
  let p := M.nominal (s,π s)
  have he : rowL1 ((1-r) • p+v) = 1-r := by
    have hl (j) : 0 ≤ ((1-r) • p+v) j := by
      have hh : r*p j ≤ (p+v) j := hdom _ _ hv j
      simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hh ⊢; linarith
    have hp : ∑ j, p j = 1 := (M.nominal_prob _).2
    have hq : ∑ j, (p+v) j = 1 := (C.true_prob _ _ hv).2
    simp only [Pi.add_apply,Finset.sum_add_distrib] at hq
    simp only [rowL1,abs_of_nonneg (hl _)]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_add_distrib,← Finset.mul_sum,hp]
    linarith
  change rowL1 ((1-r) • p+u) ≤ _
  rw [show (1-r) • p+u = ((1-r) • p+v)+(u-v) by abel]
  exact (rowL1_add_le ..).trans (add_le_add he.le hd)

/-- Without any domination information one can still use a small positive trace
parameter whenever the one-step mismatch test holds strictly. -/
theorem overlap_of_mismatch {β : ℝ} (hr : 0 ≤ r) (hnear : C.MismatchBound β) :
    C.Overlap π r (1+β+r) := by
  intro i u hu
  let p := M.nominal (i,π i)
  have he : rowL1 (p+u) ≤ 1+β := (C.trueOffsets (i,π i)).translate_proxy_mass _ _
    (C.true_prob _) (hnear _) ⟨u,hu,rfl⟩
  have hp : rowL1 (r • p) = r := by
    simp only [rowL1,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg hr,← Finset.mul_sum]
    rw [show (∑ j, |p j|) = 1 from rowL1_eq_one (M.nominal_prob _),mul_one]
  change rowL1 ((1-r) • p + u) ≤ _
  rw [show (1-r) • p + u = (p+u) + -(r • p) by rw [sub_smul,one_smul]; abel]
  exact (rowL1_add_le ..).trans (add_le_add he ((rowL1_neg _).trans hp).le)

def remainder (r : ℝ) (x : StateValues S) (s : S) := M.cost (s,π s) + M.discount *
  ((1-r) * rowDot (M.nominal (s,π s)) x + (C.proxyOffsets (s,π s)).support x)

lemma remainder_lip (h : C.Overlap π r L) (x y : StateValues S) (s : S) :
    |C.remainder π r x s - C.remainder π r y s| ≤ M.discount*L * ‖x-y‖ := by
  let p := M.nominal (s,π s)
  let U := (C.proxyOffsets (s,π s)).translate ((1-r) • p)
  have he (v) : C.remainder π r v s = M.cost (s,π s) + M.discount * U.support v := by
    unfold U remainder p
    rw [RowSet.support_translate]
    simp only [rowDot,Pi.smul_apply,smul_eq_mul,mul_assoc,Finset.mul_sum]
  have hm : ∀ q ∈ U.carrier, rowL1 q ≤ L := by rintro _ ⟨u,hu,rfl⟩; exact h s _ hu
  rw [he,he,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_of_nonneg M.discount_nonneg,mul_assoc]
  exact mul_le_mul_of_nonneg_left (U.support_lipschitz hm _ _) M.discount_nonneg

lemma overlap_lip (h : C.Overlap π r L) (hr : 0 ≤ r) (hL : 0 ≤ L) (x y : StateValues S) :
    ‖M.bellmanPolicy C.proxyOffsets π x-M.bellmanPolicy C.proxyOffsets π y‖ ≤
      M.discount*(L+r) * ‖x-y‖ := by
  have hd := M.discount_nonneg
  apply (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ M.discount*(L+r) * ‖x-y‖)).mpr
  intro s
  have he (v) : M.bellmanPolicy C.proxyOffsets π v s = C.remainder π r v s +
      M.discount*r*rowDot (M.nominal (s,π s)) v := by
    rw [Simulator.bellmanPolicy,Simulator.bellmanRows_apply,remainder]; ring
  rw [Pi.sub_apply,Real.norm_eq_abs,he,he,add_sub_add_comm,← mul_sub,← rowDot_sub_right]
  apply (abs_add_le ..).trans
  rw [abs_mul,abs_of_nonneg (mul_nonneg hd hr)]
  have hl := abs_rowDot_le (M.nominal (s,π s)) (x-y)
  rw [rowL1_eq_one (M.nominal_prob _),one_mul] at hl
  linarith only [C.remainder_lip π h x y s,mul_le_mul_of_nonneg_left hl (mul_nonneg hd hr)]

/-- The trace test also ensures a unique one-step proxy fixed point. Its bias can
use the better of the overlap and discrepancy moduli. -/
theorem overlap_solution [Fintype A] (h : C.Overlap π r L) (hr : 0 ≤ r) (hL : 0 ≤ L)
    (hk : M.discount*(L+r) < 1) {β : ℝ} (hβ : 0 ≤ β) (hnear : C.MismatchBound β) : (
    let T := M.bellmanPolicy C.proxyOffsets π
    let k := min (M.discount*(L+r)) (M.discount*(1+β))
    ∃ v, IsFixedPt T v ∧ (∀ w, IsFixedPt T w → w = v) ∧
      ‖v-C.policyValue π‖ ≤ M.discount*β*‖C.policyValue π‖/(1-k)) := by
  intro T k
  have hd := M.discount_nonneg
  have hk₀ : 0 ≤ k := le_min (by positivity) (by positivity)
  have hk₁ : k < 1 := lt_of_le_of_lt (min_le_left ..) hk
  apply C.proxy_policy_solution π hβ hnear hk₀ hk₁
  intro x y
  rw [show k * ‖x-y‖ = _ from min_mul_of_nonneg _ _ (norm_nonneg _)]
  exact le_min (C.overlap_lip π h hr hL x y) (C.proxy_policy_lipschitz π hβ hnear x y)

end
end Lemmata.RLModelMismatch.Uncertainty
