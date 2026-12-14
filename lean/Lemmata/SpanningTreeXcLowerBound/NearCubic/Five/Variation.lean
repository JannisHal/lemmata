module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Energy

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Ordered functions can share one energy bound. Charge each increment
against the running mean plus a floor. The sum of these prices is at
most a logarithm, even if there are many functions.
-/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists BranchingMoment
variable {q : ℕ} {f : ℕ → Finset V → ℝ} {σ : ℝ}

structure Chain (f : ℕ → Finset V → ℝ) : Prop where
  init : ∀ X, f 0 X = 0
  up : ∀ i X, f i X ≤ f (i+1) X
  cap : ∀ i X, f i X ≤ 1

omit [DecidableEq V] in
lemma Chain.mono (h : Chain f) (X : Finset V) : Monotone fun i => f i X :=
  monotone_nat_of_le_succ fun i => h.up i X

omit [DecidableEq V] in
lemma Chain.nn (h : Chain f) (i : ℕ) (X : Finset V) : 0 ≤ f i X :=
  (h.init X).symm.le.trans (h.mono X (Nat.zero_le i))

lemma Chain.mask (h : Chain f) (D Y : Finset V) :
    Chain fun i => masked D Y (f i) := by
  refine ⟨fun X => by simp [masked,h.init],?_, fun i => masked_le D Y (h.cap i)⟩
  intro i X
  simp only [masked]
  split
  · exact h.up i X
  · exact le_rfl

lemma Chain.mass (h : Chain f) (G : Finset V) : Monotone fun i => mean G (f i) :=
  fun _ _ hij => ber_mono (by norm_num) (by norm_num) fun X _ => h.mono X hij

lemma Chain.zero (h : Chain f) (G : Finset V) : mean G (f 0) = 0 := by
  rw [mean,show f 0 = fun _ => 0 from funext h.init,ber_const]

lemma Chain.unit (h : Chain f) (G : Finset V) (i : ℕ) : mean G (f i) ≤ 1 :=
  le_trans (ber_mono (by norm_num) (by norm_num) fun X _ => h.cap i X) (ber_const _ _ _).le

structure Floors (q m : ℕ) (σ : ℝ) : Prop where
  pos : 0 < σ
  order : 0 < q
  tiny : (m:ℝ)*(1/4)^q ≤ σ
  steps : log ((1+σ)/σ) ≤ q

def diff (f : ℕ → Finset V → ℝ) (i : ℕ) (X : Finset V) := f (i+1) X - f i X

lemma mean_diff (f : ℕ → Finset V → ℝ) (G : Finset V) (i : ℕ) :
    mean G (diff f i) = mean G (f (i+1)) - mean G (f i) := by
  simp only [mean,diff,ber,mul_sub,sum_sub_distrib]

lemma fourier_diff (f : ℕ → Finset V → ℝ) (G J : Finset V) (i : ℕ) :
    fourier G (diff f i) J = fourier G (f (i+1)) J - fourier G (f i) J := by
  simp only [fourier,diff,ber,sub_mul,mul_sub,sum_sub_distrib]

omit [DecidableEq V] in
lemma Chain.diff_nn (h : Chain f) (i : ℕ) (X : Finset V) : 0 ≤ diff f i X :=
  sub_nonneg.mpr (h.up i X)

omit [DecidableEq V] in
lemma Chain.diff_le (h : Chain f) (i : ℕ) (X : Finset V) : diff f i X ≤ 1 :=
  (sub_le_self _ (h.nn i X)).trans (h.cap _ _)

def step (f : ℕ → Finset V → ℝ) (G : Finset V) (q : ℕ) (σ : ℝ) (i : ℕ) :=
  (mean G (diff f i) + (1/4:ℝ)^q) / (mean G (f (i+1)) + σ)

lemma Chain.step_pos (h : Chain f) (G : Finset V) (q : ℕ) (hs : 0 < σ) (i : ℕ) :
    0 < step f G q σ i := by
  have hd := mean_nn G (h.diff_nn i)
  have hf := mean_nn G (h.nn (i+1))
  unfold step
  positivity

lemma log_inc {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)/y ≤ log y - log x := by
  have hl := log_le_sub_one_of_pos (div_pos hx hy)
  rw [log_div hx.ne' hy.ne'] at hl
  rw [sub_div,div_self hy.ne']
  linarith

lemma Chain.step_sum (h : Chain f) (G : Finset V) (p : Floors q m σ) :
    (∑ i ∈ range m, step f G q σ i) ≤ 2*q := by
  have hs := p.pos
  have hp (i : ℕ) := add_pos_of_nonneg_of_pos (mean_nn G (h.nn i)) hs
  have hstep (i) (_ : i ∈ range m) :
      step f G q σ i ≤
      (log (mean G (f (i+1))+σ)-log (mean G (f i)+σ)) + (1/4)^q/σ := by
    rw [step,mean_diff,add_div]
    refine add_le_add ?_ (div_le_div_of_nonneg_left (by positivity) hs
      (le_add_of_nonneg_left (mean_nn G (h.nn _))))
    simpa using log_inc (hp i) (hp (i+1))
  refine (sum_le_sum hstep).trans ?_
  rw [sum_add_distrib, sum_range_sub (fun i => log (mean G (f i)+σ)),
    h.zero,zero_add,sum_const,card_range,nsmul_eq_mul,← mul_div_assoc]
  have hh := (log_le_log (hp m) (add_le_add (h.unit G m) (le_refl σ)))
  have hs' := p.steps
  rw [log_div (by positivity) hs.ne'] at hs'
  have hq : (1:ℝ) ≤ q := by exact_mod_cast p.order
  linarith [(div_le_one hs).mpr p.tiny]

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
