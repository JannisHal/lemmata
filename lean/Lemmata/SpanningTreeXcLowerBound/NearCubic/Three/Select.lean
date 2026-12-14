module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Fees

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Deterministic selection of all the columns' data from the joint estimate. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer LinearLayer FiveLog
open BranchingSpread hiding trial
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t r : ℕ} {w : Draw (Role k t) F} {o : V → Fin k}
    {A J : Fin r → Family V} {D : Fin r × Bool → Bank V} {hi : Fin r → Bool}
    {L M : Fin r → Tier → Family V} {c P Q θ : Tier → ℝ}
    {X ξ δ η τ σ : ℝ} {ρ : Bool → ℝ} {p : Panel F W s}
    {U : Fin r → Draw (Role k t) F → Prop}
variable [Fintype V] [NeZero k]

def branch (W : Finset V) (A : Fin r → Family V) (D : Fin r × Bool → Bank V)
    (hi : Fin r → Bool) (L : Fin r → Tier → Family V) (c : Tier → ℝ)
    (w : Draw (Role k t) F) (i : Fin k) (u : Trial V) :=
  ∑ a : Fin t, blend c (fun j l => bad W (A j) (D (j,bankAt hi j l)) (L j l) w i a u)

omit [NeZero k] in
lemma branch_nn (hc : ∀ l, 0 ≤ c l) (W : Finset V) (A : Fin r → Family V)
    (D : Fin r × Bool → Bank V) (hi : Fin r → Bool) (L : Fin r → Tier → Family V)
    (w : Draw (Role k t) F) (i : Fin k) (u : Trial V) :
    0 ≤ branch W A D hi L c w i u :=
  sum_nonneg fun _ _ => blend_nn hc fun _ _ => bad_nn _ _ _ _ _ _ _ _

omit [NeZero k] in
lemma branch_bound (p : Panel F W s) (ha : 4*arity k t ≤ s)
    (hw : Function.Injective (value w)) (hc : ∀ l, 0 ≤ c l)
    (N : Finset V) (A : Fin r → Family V) (D : Fin r × Bool → Bank V)
    (hi : Fin r → Bool) (L : Fin r → Tier → Family V) (i : Fin k) :
    trial (ground N w i) F W (arity k t) (branch W A D hi L c w i) ≤
      advance N W A D hi L c w i := by
  unfold branch advance
  rw [trial_sum _ _ _ _ _ (fun a u =>
    blend c (fun j l => bad W (A j) (D (j,bankAt hi j l)) (L j l) w i a u))]
  apply sum_le_sum
  intro a _
  rw [blend_trial _ _ _ _ _ (fun j l => bad W (A j) (D (j,bankAt hi j l)) (L j l) w i a)]
  exact blend_mono hc fun j l => bad_bound p ha hw N _ _ _ i a

structure Selected (W : Finset V) (A : Fin r → Family V) (D : Fin r × Bool → Bank V)
    (hi : Fin r → Bool) (L M : Fin r → Tier → Family V)
    (U : Fin r → Draw (Role k t) F → Prop) (c : Tier → ℝ)
    (w : Draw (Role k t) F) (o : V → Fin k) : Prop where
  inj : Function.Injective (value w)
  limited : ∀ j, U j w
  cost : blend c (fun j l =>
    test (¬Good W (A j) (D (j,bankAt hi j l)) (L j l) (M j l) w o)) < 1

lemma cost_selected
    (hr : Stock N p (arity k t) K ρ δ τ σ ξ A D hi)
    (hw : Function.Injective (value w)) (hc : ∀ l, 0 ≤ c l)
    (hs : ∀ j l, L j l ⊆ J j) (R : Fin k → Trial V)
    (hm : ∀ i, (R i).mask ⊆ ground N w i)
    (ho : ∀ z ∈ F ∪ W, available D J w (o z) z (R (o z)))
    (hb : (∑ i, branch W A D hi L c w i (R i)) < 1 - upfront U L M c w) :
    blend c (fun j l => test (¬Good W (A j) (D (j,bankAt hi j l)) (L j l) (M j l) w o)) < 1 := by
  refine (blend_mono hc (fun j l => good_cost hw (hr.valid _) (hs j l) hm ho)).trans_lt ?_
  rw [blend_add,blend_sum _ (fun j l i => ∑ a, bad W (A j) (D (j,bankAt hi j l))
    (L j l) w i a (R i))]
  have he (i) : blend c (fun j l => ∑ a, bad W (A j) (D (j,bankAt hi j l))
      (L j l) w i a (R i)) = branch W A D hi L c w i (R i) :=
    blend_sum _ (fun j l a => bad W (A j) (D (j,bankAt hi j l)) (L j l) w i a (R i))
  have hpre : blend c (fun j l => test (blocked (L j l) w) + test (bent (M j l) w)) ≤
      upfront U L M c w :=
    le_add_of_nonneg_left (add_nonneg (test_nn _) (sum_nonneg fun _ _ => test_nn _))
  simp_rw [he]
  linarith

variable [Nonempty ↥F]

theorem of_total (h : Bounds F k t K U L M J c P Q θ X η)
    (hr : Stock N p (arity k t) K ρ δ τ σ ξ A D hi) (ha : 4*arity k t ≤ s)
    (ht : totalFee N W A D hi L M J U c w < 1) :
    ∃ o : V → Fin k, Selected W A D hi L M U c w o := by
  have hu := upfront_nn h.cpos U L M w
  have h₁ := sum_nonneg (s := univ) (fun i _ => advance_nn h.cpos N W A D hi L w i)
  have h₂ : 0 ≤ ∑ z ∈ F ∪ W, ∏ i, denyFee N W (arity k t) D J w i z :=
    sum_nonneg fun _ _ => prod_nonneg fun _ _ => denyFee_nn _ _ _ _ _ _ _ _
  unfold totalFee at ht
  have hs : upfront U L M c w < 1 := by linarith
  have he : test (¬ Function.Injective (value w)) + (∑ j, test (¬U j w)) < 1 :=
    lt_of_le_of_lt (le_add_of_nonneg_right
      (blend_nn h.cpos fun _ _ => add_nonneg (test_nn _) (test_nn _))) hs
  have hn j (_ : j ∈ univ) : 0 ≤ test (¬U j w) := test_nn _
  have hw : Function.Injective (value w) := by
    by_contra hm
    exact not_lt.mpr (le_add_of_le_of_nonneg (yes hm).ge (sum_nonneg hn)) he
  have hl j : U j w := by
    by_contra hn'
    have hh := (le_add_of_nonneg_of_le (test_nn _) (single_le_sum hn (mem_univ j))).trans_lt he
    exact not_lt.mpr (yes hn').ge hh
  obtain ⟨R,hm,hb,hg⟩ := greedy (U := F ∪ W) (I := univ) (ha.trans p.signal.ge)
    (ha.trans p.reserve.ge) (branch_nn h.cpos W A D hi L w)
    (branch_bound p ha hw h.cpos N A D hi L)
    (deny := fun i z u => ¬available D J w i z u) (b := denyFee N W (arity k t) D J w)
    (fun i z => le_rfl) (sub_le_self _ hu) (by linarith)
  have hh z : ∃ i, z ∈ F ∪ W → available D J w i z (R i) := by
    by_cases hz : z ∈ F ∪ W
    · obtain ⟨i,_,hi⟩ := hg z hz
      exact ⟨i,fun _ => not_not.mp hi⟩
    · exact ⟨0,fun h' => (hz h').elim⟩
  choose o ho using hh
  exact ⟨o,hw,hl,cost_selected hr hw h.cpos h.owned R (fun i => (hm i (mem_univ _)).1) ho hb⟩

theorem selection (h : Bounds F k t K U L M J c P Q θ X η)
    (hr : Stock N p (arity k t) K ρ δ τ σ ξ A D hi) (ha : 4*arity k t ≤ s)
    (hp : ∀ b, 0 ≤ ρ b) (hδ : 1000000*η*δ + padFee (arity k t) s ≤ 1/256)
    (hx : expense k t r s K c P Q θ X ξ ρ < 1) :
    ∃ (w : Draw (Role k t) F) (o : V → Fin k), Selected W A D hi L M U c w o := by
  obtain ⟨w,hw⟩ := avg_lt ((expected_total h hr ha hp hδ).trans_lt hx)
  exact ⟨w,of_total h hr ha hw⟩

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
