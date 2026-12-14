module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Variation

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A single nonnegative majorant for the Fourier coefficients at
all scales, normalized by the current regularized mean. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists BranchingMoment
variable {q : ℕ} {f : ℕ → Finset V → ℝ} {σ : ℝ}

lemma aggregate {ι κ : Type} (S : Finset ι) (T : Finset κ)
    (w : ι → ℝ) (a : κ → ℝ) (b : ι → κ → ℝ)
    (hw : ∀ i ∈ S, 0 < w i) (ha : ∀ j ∈ T, 0 ≤ a j)
    (hb : ∀ i ∈ S, (∑ j ∈ T, a j * (b i j)^2) ≤ 4 * (w i)^2) :
    (∑ j ∈ T, a j * (∑ i ∈ S, b i j)^2) ≤ 4 * (∑ i ∈ S, w i)^2 := by
  by_cases he : S = ∅
  · simp [he]
  have hp := sum_pos hw (nonempty_iff_ne_empty.mpr he)
  have hi (j) (hj : j ∈ T) :
      a j * (∑ i ∈ S, b i j)^2 ≤
        (∑ i ∈ S, a j * (b i j)^2 / w i) * (∑ i ∈ S, w i) := by
    have h := (div_le_iff₀ hp).mp (sq_sum_div_le_sum_sq_div S (fun i => b i j) hw)
    refine (mul_le_mul_of_nonneg_left h (ha j hj)).trans ?_
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hp.le
    rw [mul_sum]
    simp only [mul_div_assoc]
    exact le_rfl
  refine (sum_le_sum hi).trans ?_
  rw [← sum_mul, sum_comm, sq, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hp.le
  rw [mul_sum]
  apply sum_le_sum
  intro i his
  rw [← sum_div,div_le_iff₀ (hw i his),mul_assoc,← sq]
  exact hb i his

def changeAt (f : ℕ → Finset V → ℝ) (G : Finset V) (σ : ℝ) (i : ℕ) (J : Finset V) :=
  |fourier G (diff f i) J| / (mean G (f (i+1)) + σ)

def variation (f : ℕ → Finset V → ℝ) (G : Finset V) (σ : ℝ) (m : ℕ) (J : Finset V) :=
  ∑ i ∈ range m, changeAt f G σ i J

lemma Chain.change_nn (h : Chain f) (G : Finset V) (hs : 0 < σ)
    (i : ℕ) (J : Finset V) : 0 ≤ changeAt f G σ i J :=
  div_nonneg (abs_nonneg _) (add_nonneg (mean_nn G (h.nn _)) hs.le)

lemma Chain.var_nn (h : Chain f) (G : Finset V) (hs : 0 < σ)
    (m : ℕ) (J : Finset V) : 0 ≤ variation f G σ m J :=
  sum_nonneg fun _ _ => h.change_nn _ hs _ _

lemma Chain.mass_change (h : Chain f) (G : Finset V) (hq : 0 < q)
    (i : ℕ) (σ : ℝ) :
    (∑ J ∈ G.powerset, (base q)^J.card * (changeAt f G σ i J)^2)
      ≤ 4 * (step f G q σ i)^2 := by
  have he := energy_sum G hq (f := diff f i) (g := diff f i)
    (fun X => (abs_of_nonneg (h.diff_nn _ X)).le) (h.diff_le i)
  simp only [changeAt,step,div_pow,← mul_div_assoc,← sum_div]
  simp only [div_pow] at he
  exact div_le_div_of_nonneg_right he (sq_nonneg _)

lemma Chain.mass_var (h : Chain f) (G : Finset V) (p : Floors q m σ) :
    (∑ J ∈ G.powerset, (base q)^J.card * (variation f G σ m J)^2)
      ≤ 16 * (q:ℝ)^2 := by
  have hp := base_pos p.order
  refine (aggregate (range m) G.powerset (step f G q σ)
    (fun J => (base q)^J.card) (changeAt f G σ)
    (fun _ _ => h.step_pos G q p.pos _) (fun _ _ => by positivity)
    (fun _ _ => h.mass_change G p.order _ σ)).trans ?_
  have hs := sum_nonneg (s := range m) fun i _ => (h.step_pos G q p.pos i).le
  linarith [pow_le_pow_left₀ hs (h.step_sum G p) 2]

lemma Chain.dom (h : Chain f) (G : Finset V) (hs : 0 < σ)
    {t : ℕ} (ht : t ≤ m) (J : Finset V) :
    |fourier G (f t) J| ≤ (mean G (f t)+σ)*variation f G σ m J := by
  have he : (∑ i ∈ range t, fourier G (diff f i) J) = fourier G (f t) J := by
    simp_rw [fourier_diff]
    rw [sum_range_sub (fun i => fourier G (f i) J)]
    have hz : fourier G (f 0) J = 0 := by simp [fourier,h.init,ber_const]
    rw [hz,sub_zero]
  have hp := add_pos_of_nonneg_of_pos (mean_nn G (h.nn t)) hs
  rw [← he]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (range_mono ht) (fun i _ _ => h.change_nn G hs i J)) hp.le)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hp' := add_pos_of_nonneg_of_pos (mean_nn G (h.nn (i+1))) hs
  have hle : mean G (f (i+1)) + σ ≤ mean G (f t) + σ :=
    add_le_add (h.mass G (Nat.succ_le_iff.mpr (mem_range.mp hi))) le_rfl
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hle (h.change_nn G hs i J))
  rw [changeAt,mul_div_cancel₀ _ hp'.ne']

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
