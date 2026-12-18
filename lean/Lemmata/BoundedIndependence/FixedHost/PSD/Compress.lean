module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Means
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

/-! Compress at degree d, transfer the noise to the dual matrix,
and test the full polynomial approximant on the original support. -/

variable {I X R : Type} [DecidableEq I] [Fintype I] [Fintype X]

def compress (φ : X → Cube I) (d : ℕ) (s : ℝ) (A : X → Mat R) (z : Cube I) : Mat R :=
  Matrix.of fun i j => smear φ d s (entry A i j) z

variable (φ : X → Cube I) (d : ℕ) (s : ℝ) (A : X → Mat R)

lemma compress_entry (i j : R) : entry (compress φ d s A) i j = smear φ d s (entry A i j) := rfl

lemma scalar_exact (f : X → ℝ) {p : Field I} (hp : Degree d p) :
    dot (smear φ d 1 f) p = dot f (fun x => p (φ x)) := by
  have he := smear_dual φ d 1 f p (coeff id p)
  unfold Degree at hp
  rw [hp] at he
  simpa [damp,sub_eq_zero] using he

lemma scalar_dual (f : X → ℝ) (q : Field I) :
    dot (smear φ d s f) q = dot (smear φ d 1 f) (noise s q) := by
  have hc (S) : coeff (id : Cube I → Cube I) (noise s q) S = damp s (coeff id q) S :=
    (cube_uniform (2*Fintype.card I)).coeff_poly le_rfl _ low_of_mem
  rw [dot_comm (smear _ _ _ _),dot_comm (smear _ _ _ _)]
  rw [show dot q (smear φ d s f) = _ from dot_poly id q d (damp s (coeff φ f)),
    show dot (noise s q) (smear φ d 1 f) = _ from
      dot_poly id (noise s q) d (damp 1 (coeff φ f))]
  exact sum_congr rfl fun S _ => by rw [hc]; simp [damp,mul_assoc,mul_left_comm]

lemma compress_sym (ha : ∀ x, (A x).PosSemidef) (z : Cube I) :
    (compress φ d s A z).IsHermitian := by
  refine IsHermitian.ext fun i j => ?_
  have he : entry A j i = entry A i j := funext fun x => by
    simpa [entry] using (ha x).isHermitian.apply i j
  simp only [compress,of_apply,star_trivial,he]

variable [Fintype R]

lemma compress_exact {P : Cube I → Mat R} (hp : ∀ i j, Degree d (entry P i j)) :
    cross (compress φ d 1 A) P = cross A (fun x => P (φ x)) := by
  rw [cross_entries,cross_entries]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => scalar_exact φ d _ (hp i j)

lemma compress_dual (Q : Cube I → Mat R) :
    cross (compress φ d s A) Q = cross (compress φ d 1 A)
      (fun z => Matrix.of (fun i j => noise s (entry Q i j) z)) := by
  rw [cross_entries,cross_entries]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => scalar_dual φ d s _ (entry Q i j)

variable {φ d s A} {t : ℕ} [Nonempty X]

lemma size_compress (hφ : UniformTo φ t) (hd : 2*d ≤ t) (hs : 0 ≤ s)
    (hs' : s ≤ 1) (A : X → Mat R) : size (compress φ d s A) ≤ size A := by
  apply Real.sqrt_le_sqrt
  rw [cross_self,cross_self]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    norm_smear hφ hd hs hs' (entry A i j)

variable [DecidableEq R]

lemma negative_bound (hφ : UniformTo φ t) (hd : 2*d ≤ t) {u : ℝ} (hu : 0 < u)
    (hA : ∀ x, (A x).PosSemidef) :
    size (minus (compress φ d (rho u) A)) ≤
      (Fintype.card R:ℝ) * (27*exp (-(speed u*d))*size A) := by
  let Z := compress φ d (rho u) A
  let B := compress φ d 1 A
  let Q := minus Z
  let M := fun z => Matrix.of (fun i j => heat u (entry Q i j) z)
  have hc : cross B M = -(size Q)^2 := by
    have hh := compress_dual φ d (rho u) A Q
    exact hh.symm.trans (cross_neg (compress_sym φ d _ A hA))
  have hQ : ∀ z, (Q z).PosSemidef := fun z => negative_pos (Z z)
  obtain ⟨P,hP,hL,hE⟩ := approximate hQ hu d
  have hp : 0 ≤ cross B P := by
    unfold B
    rw [compress_exact φ d A hL]
    exact cross_pos hA (fun x => hP _)
  have he : size Q ^ 2 ≤ size B * size (fun x => M x - P x) := by
    rw [mul_comm]
    refine le_trans ?_ (cross_cs _ _)
    rw [cross_sub,cross_comm M,cross_comm P,hc]
    linarith [neg_le_abs (-(size Q)^2 - cross B P)]
  have hh := he.trans (mul_le_mul (size_compress hφ hd zero_le_one le_rfl A)
    hE (size_nn _) (size_nn _))
  change size Q ≤ _
  rcases (size_nn Q).eq_or_lt with hz|hz
  · rw [← hz]
    have := size_nn A
    positivity
  · apply le_of_mul_le_mul_left _ hz
    linarith

variable {Y : Type} [Fintype Y] [Nonempty Y] {ψ : Y → Cube I} {B : Y → Mat R}

lemma lower_pair (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (hd : 2*d ≤ t)
    {u : ℝ} (hu : 0 < u) (hA : ∀ x, (A x).PosSemidef) (hB : ∀ y, (B y).PosSemidef) :
    -(54 * Fintype.card R * exp (-(speed u*d)) * size A * size B) ≤
      cross (compress φ d (rho u) A) (compress ψ d (rho u) B) := by
  apply le_trans _ (cross_lower (compress_sym φ d _ A hA) (compress_sym ψ d _ B hB))
  have hl := negative_bound hφ hd hu hA
  have hr := negative_bound hψ hd hu hB
  have hp := size_nn A
  have hq := size_nn B
  have hs := (rho_pos u).le
  have hs' := rho_le hu.le
  have h1 := mul_le_mul hl (size_compress hψ hd hs hs' B) (size_nn _) (by positivity)
  have h2 := mul_le_mul (size_compress hφ hd hs hs' A) hr (size_nn _) hp
  linarith

end FixedHost.Rank.PSD
