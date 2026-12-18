module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Trace
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

/-! Average Frobenius inner products. -/
variable {R X : Type} [Fintype R] [Fintype X]

def cross (A B : X → Mat R) := 𝔼 x, pair (A x) (B x)
def size (A : X → Mat R) := √(cross A A)

lemma cross_comm (A B : X → Mat R) : cross A B = cross B A := by
  simp only [cross,pair_comm]

lemma cross_sub (A B C : X → Mat R) :
    cross (fun x => A x - B x) C = cross A C - cross B C := by
  simp only [cross,pair_sub,expect_sub_distrib]

lemma cross_smul (t : ℝ) (A B : X → Mat R) :
    cross (fun x => t • A x) B = t * cross A B := by
  simp only [cross,pair_smul,mul_expect]

lemma cross_entries (A B : X → Mat R) :
    cross A B = ∑ i, ∑ j, dot (entry A i j) (entry B i j) := by
  simp only [cross,pair,expect_sum_comm,dot,entry]

lemma cross_self (A : X → Mat R) :
    cross A A = ∑ i, ∑ j, square (entry A i j) := by
  simp only [cross_entries,self_dot]

lemma cross_pos {A B : X → Mat R} (ha : ∀ x, (A x).PosSemidef) (hb : ∀ x, (B x).PosSemidef) :
    0 ≤ cross A B := expect_nonneg fun x _ => pair_nn (ha x) (hb x)

lemma cross_self_nn (A : X → Mat R) : 0 ≤ cross A A := expect_nonneg fun _ _ => pair_self_nn _

lemma size_nn (A : X → Mat R) : 0 ≤ size A := Real.sqrt_nonneg _
lemma size_sq (A : X → Mat R) : size A ^ 2 = cross A A := Real.sq_sqrt (cross_self_nn _)

lemma cross_diff (A B : X → Mat R) (t : ℝ) :
    0 ≤ cross A A - 2*t*cross A B + t^2*cross B B := by
  have hh := cross_self_nn (fun x => A x - t • B x)
  rw [cross_sub,cross_smul,cross_comm A,cross_sub,cross_smul,
    cross_comm B (fun x => _ - _),cross_sub,cross_smul,cross_comm B A] at hh
  linarith

lemma cross_cs (A B : X → Mat R) : |cross A B| ≤ size A * size B := by
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) (mul_nonneg (size_nn _) (size_nn _))
    (by decide : 2 ≠ 0)).mp
  rw [sq_abs,mul_pow,size_sq,size_sq]
  rcases (cross_self_nn B).eq_or_lt with h|h
  · by_cases hz : cross A B = 0
    · rw [hz,← h]; simp
    have hu := cross_diff A B ((cross A A + 1)/(2 * cross A B))
    rw [← h,mul_zero,add_zero] at hu
    have he : 2*((cross A A+1)/(2*cross A B))*cross A B = cross A A + 1 := by field_simp
    linarith
  · have hh := cross_diff A B (cross A B / cross B B)
    field_simp at hh
    linarith

lemma size_trace [Nonempty X] {A : X → Mat R} {K : ℝ}
    (hA : ∀ x, (A x).PosSemidef) (h : ∀ x, (A x).trace ≤ K) : size A ≤ K := by
  have hk := (hA (Classical.arbitrary X)).trace_nonneg.trans (h _)
  apply (pow_le_pow_iff_left₀ (size_nn A) hk (by decide : 2 ≠ 0)).mp
  rw [size_sq]
  exact expect_le univ_nonempty fun x _ => (pair_trace_sq (hA x)).trans
    (pow_le_pow_left₀ (hA x).trace_nonneg (h x) _)

lemma size_bound {A : X → Mat R} {K : ℝ} (hk : 0 ≤ K) (h : ∀ i j, square (entry A i j) ≤ K^2) :
    size A ≤ Fintype.card R * K := by
  apply (pow_le_pow_iff_left₀ (size_nn A) (by positivity) (by decide : 2 ≠ 0)).mp
  rw [size_sq,cross_self]
  refine (sum_le_sum (s := univ) (fun i _ =>
    sum_le_sum (s := univ) (fun j _ => h i j))).trans ?_
  simp only [sum_const,card_univ,nsmul_eq_mul]
  exact le_of_eq (by ring)

variable [DecidableEq R]

def plus (A : X → Mat R) : X → Mat R := fun x => positivePart (A x)
def minus (A : X → Mat R) : X → Mat R := fun x => negativePart (A x)

variable {A B : X → Mat R}

omit [Fintype X] in
lemma parts (ha : ∀ x, (A x).IsHermitian) : (fun x => plus A x - minus A x) = A :=
  funext fun x => split (ha x)

lemma cross_neg (ha : ∀ x, (A x).IsHermitian) :
    cross A (minus A) = -(size (minus A))^2 := by
  rw [size_sq]
  simp only [cross,minus,pair_negative (ha _),expect_neg_distrib]

lemma size_plus (ha : ∀ x, (A x).IsHermitian) : size (plus A) ≤ size A :=
  Real.sqrt_le_sqrt (expect_le_expect fun x _ => pair_positive (ha x))

lemma cross_lower (ha : ∀ x, (A x).IsHermitian) (hb : ∀ x, (B x).IsHermitian) :
    -(size (minus A) * size B) - size A * size (minus B) ≤ cross A B := by
  have hh : cross A B = cross (plus A) (plus B) - cross (plus A) (minus B) -
      cross (minus A) B := by
    calc
      _ = cross (fun x => plus A x - minus A x) B := by rw [parts ha]
      _ = cross (plus A) (fun x => plus B x - minus B x) - cross (minus A) B := by
        rw [parts hb,cross_sub]
      _ = _ := by
        rw [cross_comm (plus A),cross_sub,cross_comm (plus B),cross_comm (minus B)]
  have hp : 0 ≤ cross (plus A) (plus B) :=
    cross_pos (fun _ => positive_pos _) (fun _ => positive_pos _)
  have he := (le_abs_self _).trans ((cross_cs (plus A) (minus B)).trans
    (mul_le_mul_of_nonneg_right (size_plus ha) (size_nn _)))
  linarith [(le_abs_self _).trans (cross_cs (minus A) B)]

variable {I : Type} [DecidableEq I] [Fintype I]

lemma approximate {M : Cube I → Mat R} (hm : ∀ x, (M x).PosSemidef)
    {u : ℝ} (hu : 0 < u) (d : ℕ) :
    ∃ P : Cube I → Mat R, (∀ x, (P x).PosSemidef) ∧ (∀ i j, Degree d (entry P i j)) ∧
      size (fun x => Matrix.of (fun i j => heat u (entry M i j) x) - P x) ≤
        (Fintype.card R:ℝ) * (27*exp (-(speed u*d))*size M) := by
  let g := fun x => √(pair (M x) (M x))
  have hg (x) : 0 ≤ g x := Real.sqrt_nonneg _
  have hd : Dominates (forms M) g := fun w x => (le_abs_self _).trans (quad_pair _ _)
  have he : len g = size M := by
    have hh (x) : g x ^ 2 = pair (M x) (M x) := Real.sq_sqrt (pair_self_nn _)
    simp only [len,square,hh,size,cross]
  obtain ⟨P,hP,hL,hE⟩ := positive_approx hu d hm hg hd
  rw [he] at hE
  have hp := size_nn M
  refine ⟨P,hP,hL,size_bound (by positivity) ?_⟩
  intro i j
  have hh := pow_le_pow_left₀ (len_nn _) (hE i j) 2
  rw [len_sq] at hh
  exact hh

end FixedHost.Rank.PSD
