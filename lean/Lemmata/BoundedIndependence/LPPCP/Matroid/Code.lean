module

public import Lemmata.BoundedIndependence.LPPCP.Frontier.Precision
public import Lemmata.BoundedIndependence.LPPCP.Distant

/-! Simultaneous primal and dual distance by an elementary first moment argument.
The primal penalty uses the product kernel. The character sum for a dual mask
is either zero or the whole message space, and has expectation one. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Real
namespace LPPCP.Bases
variable {k m n : ℕ}

private def array (a : Fin m → Cube k) : System k m := fun i => support (a i)

private lemma swap (x y : Cube k) : chi (support x) y = chi (support y) x := by
  unfold chi support; rw [prod_filter,prod_filter]; apply prod_congr rfl
  intro i _; cases x i <;> cases y i <;> simp [bit]

private lemma fair {x : Cube k} (hx : x ≠ zeroWord k) :
    (U k).avg (fun a => bit (parity (support a) x)) = 0 := by
  have hn : support x ≠ ∅ := by
    intro h; apply hx; funext i; by_contra hb
    have hi : i ∈ support x := by simp [support]; simpa [zeroWord] using hb
    simp [h] at hi
  simp_rw [bit_parity,fun a => swap a x]; exact U_chi _ hn

private def scores (S : Mask m) (A : System k m) := ∑ x, chi S (eval A x)

private lemma dichotomy (A : System k m) (S : Mask m) :
    (scores S A = 0 ∧ ∃ x, parity S (eval A x) = true) ∨ scores S A = 2^k := by
  by_cases h : ∃ x, parity S (eval A x) = true
  · refine Or.inl ⟨?_,h⟩
    obtain ⟨z,hz⟩ := h
    have hχ : chi S (eval A z) = -1 := by rw [← bit_parity,hz]; rfl
    let e : Cube k ≃ Cube k := ⟨xor z,xor z,xor_cancel z,xor_cancel z⟩
    have he : (∑ x, chi S (eval A (xor z x))) = scores S A := Fintype.sum_equiv e _ _ fun _ => rfl
    simp only [eval_xor,chi_xor,hχ,neg_one_mul,sum_neg_distrib,scores] at he
    unfold scores; linarith
  · right; push Not at h
    have hf (x) : chi S (eval A x) = 1 := by
      rw [← bit_parity, Bool.eq_false_iff.mpr (h x)]; rfl
    simp [scores,hf]

private lemma expected_score (S : Mask m) (hs : S ≠ ∅) :
    ((U k).iid m).avg (fun a => scores S (array a)) = 1 := by
  let μ := (U k).iid m
  have hz : μ.avg (fun a => chi S (eval (array a) (zeroWord k))) = 1 := by
    simp [chi,zeroWord,bit]
  have he (x : Cube k) (hx : x ≠ zeroWord k) : μ.avg (fun a => chi S (eval (array a) x)) = 0 := by
    have h := (U k).iid_separate (fun i : Fin m => if i ∈ S then fun b => bit (parity (support b) x)
      else fun _ => 1)
    simp only [ite_apply,apply_ite (Law.avg (U k)),Law.const,fair hx] at h
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs
    have hp : (∏ j : Fin m, if j ∈ S then (0:ℝ) else 1) = 0 :=
      Finset.prod_eq_zero (mem_univ i) (by simp [hi])
    rw [hp] at h
    simpa only [prod_ite_mem_eq,μ,chi,eval,array] using h
  unfold scores; rw [Law.sum,sum_eq_single (zeroWord k)]
  · exact hz
  · exact fun x _ hx => he x hx
  · simp

private def primal (A : System k m) :=
  ∑ x ∈ univ.erase (zeroWord k), densityKernel (1/3) (zeroWord m) (eval A x)

private lemma expected_primal (k m : ℕ) :
    ((U k).iid m).avg (fun a => primal (array a)) ≤ 2^k := by
  have h (x : Cube k) (hx : x ≠ zeroWord k) : ((U k).iid m).avg
      (fun a => densityKernel (1/3) (zeroWord m) (eval (array a) x)) = 1 := by
    have he := (U k).iid_product m (fun b => 1 + (1/3) * bit (parity (support b) x))
    rw [Law.add,Law.const,Law.smul,fair hx] at he
    simpa [densityKernel,zeroWord,show bit false = 1 from rfl,eval,array] using he
  unfold primal; rw [Law.sum]
  apply le_trans (sum_le_card_nsmul _ _ 1 (fun x hx => (h x (mem_erase.mp hx).1).le))
  rw [nsmul_eq_mul,mul_one]
  simp

private def masks (m n : ℕ) := (univ : Finset (Mask m)).filter fun S => S.card ≤ n ∧ S ≠ ∅

private lemma short_count (n : ℕ) : ((masks (256*n) n).card:ℝ) ≤ 2^(14*n) := by
  let r : ℝ := 1/64
  let s := masks (256*n) n
  have h₁ : (s.card:ℝ) * r^n ≤ ∑ S ∈ s, r^S.card := by
    rw [← nsmul_eq_mul,← sum_const]
    exact sum_le_sum fun S hS => pow_le_pow_of_le_one (by unfold r; norm_num)
      (by unfold r; norm_num) (mem_filter.mp hS).2.1
  have h₂ : (∑ S ∈ s, r^S.card) ≤ ∑ S : Mask (256*n), r^S.card :=
    sum_le_sum_of_subset_of_nonneg (subset_univ s) (fun _ _ _ => by unfold r; positivity)
  have he : (1+r)^(256*n) = ∑ S : Mask (256*n), r^S.card := by
    simpa using prod_one_add (f := fun _ : Fin (256*n) => r) univ
  rw [← he] at h₂
  apply le_of_mul_le_mul_right _ (by unfold r; positivity : 0 < r^n)
  apply le_trans (h₁.trans h₂)
  rw [pow_mul,pow_mul,← mul_pow]
  exact pow_le_pow_left₀ (by unfold r; positivity) (by unfold r; norm_num) _

private def dual (n : ℕ) (A : System k m) := ∑ S ∈ masks m n, scores S A

private lemma score_nn (S : Mask m) (A : System k m) : 0 ≤ scores S A := by
  rcases dichotomy A S with h|h
  · exact h.1.ge
  · rw [h]; positivity

private lemma expected_dual (k n : ℕ) :
    ((U k).iid (256*n)).avg (fun a => dual n (array a)) ≤ 2^(14*n) := by
  unfold dual; rw [Law.sum]
  apply le_trans (sum_le_card_nsmul _ _ 1 (fun S hS => (expected_score S (mem_filter.mp hS).2.2).le))
  simpa using short_count n

/-- A binary linear map on `24 n` bits with `256 n` output bits, dual distance
strictly larger than `n`, and any two different messages at distance ≥ `2 n`. -/
theorem good_code (n : ℕ) (hn : 0 < n) :
    ∃ A : System (24*n) (256*n), DualDistance A n ∧
      ∀ x y, x ≠ y → 2*(n:ℝ) ≤ dist (eval A x) (eval A y) := by
  let μ := (U (24*n)).iid (256*n)
  let F := fun a : Fin (256*n) → Cube (24*n) => primal (array a) + 2 * dual n (array a)
  have he : μ.avg F < 2^(24*n+1) := by
    unfold F μ; rw [Law.add,Law.smul,pow_succ]
    have hh : 2 * (2:ℝ)^(14*n) < 2^(24*n) := by
      rw [← pow_succ']; exact pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith only [hh,expected_primal (24*n) (256*n),expected_dual (24*n) n]
  obtain ⟨a,_,ha⟩ := exists_min_image univ F univ_nonempty
  have ha' : F a ≤ μ.avg F := by simpa using μ.mono (f := fun _ => F a) (g := F) (fun y => ha y (mem_univ y))
  let A := array a
  have h : primal A + 2 * dual n A < 2^(24*n+1) := ha'.trans_lt he
  have hp : 0 ≤ primal A := sum_nonneg fun _ _ => kernel_pos (by norm_num) (by norm_num) _ _
  have hd : 0 ≤ dual n A := sum_nonneg fun _ _ => score_nn _ _
  refine ⟨A,?_,?_⟩
  · intro S hs hs'
    rcases dichotomy A S with hh|hh
    · exact hh.2
    have hw : scores S A ≤ dual n A := single_le_sum (f := fun J => scores J A)
      (fun _ _ => score_nn _ _) (mem_filter.mpr ⟨mem_univ _,hs,hs'⟩)
    rw [pow_succ] at h; linarith only [hh,hp,hw,h]
  · intro x y hxy
    have hx : xor x y ≠ zeroWord (24*n) := by
      intro heq; have he' := xor_cancel x y; rw [heq,xor_zero] at he'; exact hxy he'
    have hw : densityKernel (1/3) (zeroWord (256*n)) (eval A (xor x y)) ≤ primal A :=
      single_le_sum (f := fun z => densityKernel (1/3) (zeroWord (256*n)) (eval A z))
        (fun _ _ => kernel_pos (by norm_num) (by norm_num) _ _) (mem_erase.mpr ⟨hx,mem_univ _⟩)
    have hb : (2:ℝ)^(24*n+1) ≤ exp (((256*n:ℕ):ℝ)*(1/3)^2) := by
      apply le_trans (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (show 2 ≤ exp 1 by linarith [add_one_le_exp 1]) _)
      rw [← exp_nat_mul,exp_le_exp]; push_cast
      linarith [show (1:ℝ) ≤ n by exact_mod_cast hn]
    by_contra! hlt
    have hlt' : dist (zeroWord (256*n)) (eval A (xor x y)) < (1/2-1/3)*((256*n:ℕ):ℝ) := by
      rw [dist_wt,zero_xor,eval_xor,← dist_wt]; push_cast; linarith
    linarith only [kernel_large (by norm_num : (0:ℝ) < 1/3) (by norm_num) _ _ hlt',hb,hw,h,hd]
end LPPCP.Bases
