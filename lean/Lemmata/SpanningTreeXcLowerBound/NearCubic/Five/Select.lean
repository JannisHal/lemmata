module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Fees

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Turn the expected cost into one fixed core and one everywhere
defined owner map with the claimed weighted comparison bound. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable [Fintype V] {k r : ℕ} [NeZero k] {w : Draw (Role k) F} {o : V → Fin k}
    {ι : Type} [Fintype ι] {A M J : Fin r → Family V} {D : Fin r → Bank V}
    {L : Fin r → ι → Family V} {c θ P : ι → ℝ} {ξ Q η ρ δ ν : ℝ}
variable {p : Panel F W s}

def branch (W : Finset V) (A : Fin r → Family V) (D : Fin r → Bank V)
    (L : Fin r → ι → Family V) (c : ι → ℝ) (w : Draw (Role k) F) (i : Fin k) (u : Trial V) :=
  obstruction (label w (x i)) (endpoint w i) u +
    blend c (fun j t => bad W (A j) (D j) (L j t) w i u)

omit [NeZero k] in
lemma branch_nn (hc : ∀ t, 0 ≤ c t) (W : Finset V) (A : Fin r → Family V)
    (D : Fin r → Bank V) (L : Fin r → ι → Family V) (w : Draw (Role k) F)
    (i : Fin k) (u : Trial V) : 0 ≤ branch W A D L c w i u :=
  add_nonneg (ob_nn _ _ _) (blend_nn hc fun _ _ => bad_nn _ _ _ _ _ _ _)

omit [NeZero k] in
lemma branch_bound (p : Panel F W s) (ha : 4*(4*k-3) ≤ s) (hw : Function.Injective (value w))
    (hc : ∀ t, 0 ≤ c t) (N : Finset V) (A : Fin r → Family V) (D : Fin r → Bank V)
    (L : Fin r → ι → Family V) (i : Fin k) :
    trial (ground N w i) F W (4*k-3) (branch W A D L c w i) ≤ advance N W s A D L c w i := by
  unfold branch
  rw [trial_add,blend_trial _ _ _ _ _ (fun j t => bad W (A j) (D j) (L j t) w i)]
  exact add_le_add (p.pad_ob ha _ _ _) (blend_mono hc fun j t => bad_bound p ha hw N _ _ _ i)

structure Selected (W : Finset V) (A : Fin r → Family V) (D : Fin r → Bank V)
    (L : Fin r → ι → Family V) (M : Fin r → Family V) (c : ι → ℝ)
    (w : Draw (Role k) F) (o : V → Fin k) : Prop where
  inj : Function.Injective (value w)
  limited : ∀ j, ∃ X, Covers (core w) X (M j)
  cost : blend c (fun j t => test (¬Good W (A j) (D j) (L j t) w o)) < 1

lemma cost_selected
    (hr : Ready N p (4*k-3) K δ ρ ν A D)
    (hw : Function.Injective (value w)) (hc : ∀ t, 0 ≤ c t)
    (hs : ∀ j t, L j t ⊆ J j) (R : Fin k → Trial V)
    (hm : ∀ i, (R i).mask ⊆ ground N w i)
    (ho : ∀ z ∈ F ∪ W, ¬denied D J w (o z) z (R (o z)))
    (hb : (∑ i, branch W A D L c w i (R i)) < 1 - upfront M L c w) :
    blend c (fun j t => test (¬Good W (A j) (D j) (L j t) w o)) < 1 := by
  have hp (i) : obstruction (label w (x i)) (endpoint w i) (R i) < 1 := by
    have hsum := single_le_sum (s := univ)
      (fun i _ => branch_nn hc W A D L w i (R i)) (mem_univ i)
    have hh : obstruction (label w (x i)) (endpoint w i) (R i) ≤ branch W A D L c w i (R i) :=
      le_add_of_nonneg_right (blend_nn hc fun _ _ => bad_nn _ _ _ _ _ _ _)
    exact (hh.trans hsum).trans_lt (hb.trans_le (sub_le_self _ (upfront_nn hc M L w)))
  refine (blend_mono hc (fun j t => good_cost hw (hr.valid j) (hs j t) hm hp ho)).trans_lt ?_
  rw [blend_add,blend_sum _ (fun j t i => bad W (A j) (D j) (L j t) w i (R i))]
  have he := sum_le_sum (s := univ) fun i _ => le_add_of_nonneg_left
    (a := blend c (fun j t => bad W (A j) (D j) (L j t) w i (R i)))
      (ob_nn (label w (x i)) (endpoint w i) (R i))
  have hpre : blend c (fun j t => test (blocked (L j t) w)) ≤ upfront M L c w :=
    le_add_of_nonneg_left (add_nonneg (test_nn _) (sum_nonneg fun _ _ => test_nn _))
  exact (add_le_add hpre he).trans_lt (by
    change upfront M L c w + ∑ i, branch W A D L c w i (R i) < _
    linarith)

variable [Nonempty ↥F]

theorem of_total (h : Bounds F k K L J M c P θ Q ξ η)
    (hr : Ready N p (4*k-3) K δ ρ ν A D) (ha : 4*(4*k-3) ≤ s)
    (ht : totalFee N W s A D L J M c w < 1) :
    ∃ o : V → Fin k, Selected W A D L M c w o := by
  have hu := upfront_nn h.cpos M L w
  have h₁ := sum_nonneg (s := univ) (fun i _ => advance_nn h.cpos N W s A D L w i)
  have h₂ : 0 ≤ ∑ z ∈ F ∪ W, ∏ i, denyFee N (4*k-3) s D J w i z :=
    sum_nonneg fun _ _ => prod_nonneg fun _ _ => denyFee_nn _ _ _ _ _ _ _ _
  unfold totalFee at ht
  have hs : upfront M L c w < 1 := by linarith
  have he : test (¬ Function.Injective (value w)) + (∑ j, test (crowd (M j) (core w))) < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right (blend_nn h.cpos fun _ _ => test_nn _)) hs
  have hn j (_ : j ∈ univ) : 0 ≤ test (crowd (M j) (core w)) := test_nn _
  have hw : Function.Injective (value w) := by
    by_contra hm
    exact not_lt.mpr (le_add_of_le_of_nonneg (yes hm).ge (sum_nonneg hn)) he
  have hl j : ∃ X, Covers (core w) X (M j) := by
    by_contra hn'
    have hh := (le_add_of_nonneg_of_le (test_nn _) (single_le_sum hn (mem_univ j))).trans_lt he
    exact not_lt.mpr (yes (show crowd (M j) (core w) from hn')).ge hh
  obtain ⟨R,hm,hb,hg⟩ := greedy (U := F ∪ W) (I := univ) (ha.trans p.signal.ge)
    (ha.trans p.reserve.ge) (branch_nn h.cpos W A D L w)
    (branch_bound p ha hw h.cpos N A D L) (p.denied_bound ha N D J w)
    (sub_le_self _ hu) (by linarith)
  have hh z : ∃ i, z ∈ F ∪ W → ¬denied D J w i z (R i) := by
    by_cases hz : z ∈ F ∪ W
    · obtain ⟨i,_,hi⟩ := hg z hz
      exact ⟨i,fun _ => hi⟩
    · exact ⟨0,fun h' => (hz h').elim⟩
  choose o ho using hh
  exact ⟨o,hw,hl,cost_selected hr hw h.cpos h.owned R (fun i => (hm i (mem_univ _)).1) ho hb⟩

theorem selection (h : Bounds F k K L J M c P θ Q ξ η)
    (hr : Ready N p (4*k-3) K δ ρ ν A D) (ha : 4*(4*k-3) ≤ s) (hp : 0 ≤ ρ)
    (hδ : 7/8 + padFee (4*k-3) s + 64*η*δ ≤ 15/16)
    (hx : expense k r s K c P θ Q ξ ρ < 1) :
    ∃ (w : Draw (Role k) F) (o : V → Fin k), Selected W A D L M c w o := by
  obtain ⟨w,hw⟩ := avg_lt ((expected_total h hr ha hp hδ).trans_lt hx)
  exact ⟨w,of_total h hr ha hw⟩

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
