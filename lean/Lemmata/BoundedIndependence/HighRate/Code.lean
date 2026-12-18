module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Projection
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Reed--Solomon codes of Appendix D of the main paper, evaluated at all elements of a finite
field. The codewords are the evaluation vectors of the polynomials of degree less than `k`. They
project onto every set of at most `k` coordinates, two different codewords agree in fewer than `k`
coordinates, and a codeword and a codeword shifted by the evaluations of `X^k` agree in at most
`k` coordinates. -/
noncomputable section
open Finset Polynomial
open FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid
open scoped Classical
set_option linter.unusedSectionVars false
namespace HighRate
variable {F : Type} [_root_.Field F] [Fintype F] {K k : ℕ}

/-- Evaluation of a polynomial at the nodes. -/
def evalAt (v : Fin K ≃ F) (k : ℕ) : degreeLT F k →ₗ[F] Vec F K where
  toFun p := fun i => p.val.eval (v i)
  map_add' p q := by funext i; simp
  map_smul' c p := by funext i; simp

/-- The Reed--Solomon code: evaluation vectors of polynomials of degree less than `k`. -/
def rs (v : Fin K ≃ F) (k : ℕ) : Submodule F (Vec F K) := LinearMap.range (evalAt v k)

/-- The shift: evaluations of `X^k`. -/
def shift (v : Fin K ≃ F) (k : ℕ) : Vec F K := fun i => (v i)^k

lemma mem_rs {v : Fin K ≃ F} {x : Vec F K} :
    x ∈ rs v k ↔ ∃ p : F[X], p.degree < k ∧ ∀ i, x i = p.eval (v i) := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.val, mem_degreeLT.mp p.property, fun i => rfl⟩
  · rintro ⟨p, hp, hx⟩
    exact ⟨⟨p, mem_degreeLT.mpr hp⟩, funext fun i => (hx i).symm⟩

/-- Interpolation: the code projects onto every set of at most `k` coordinates. -/
theorem projects (v : Fin K ≃ F) : Projects (rs v k) k := by
  intro T hT g
  let p := Lagrange.interpolate T (fun i => v i) g
  have hinj : Set.InjOn (fun i => v i) (T : Set (Fin K)) := fun a _ b _ h => v.injective h
  have hd : p.degree < k := (Lagrange.degree_interpolate_lt g hinj).trans_le (by exact_mod_cast hT)
  refine ⟨⟨fun i => p.eval (v i), mem_rs.mpr ⟨p, hd, fun i => rfl⟩⟩, fun i hi => ?_⟩
  exact Lagrange.eval_interpolate_at_node g hinj hi

/-- A nonzero polynomial vanishes at at most its degree many nodes. -/
lemma zeros_le (v : Fin K ≃ F) {p : F[X]} (hp : p ≠ 0) :
    (univ.filter fun i => p.eval (v i) = 0).card ≤ p.natDegree := by
  have h := card_le_degree_of_subset_roots (p := p)
    (Z := (univ.filter fun i => p.eval (v i) = 0).image v) (by
      intro a ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp ha)
      exact (mem_roots hp).mpr (by simpa using (Finset.mem_filter.mp hi).2))
  rwa [card_image_of_injective _ v.injective] at h

/-- Two different codewords agree in fewer than `k` coordinates. -/
theorem agree_lt (v : Fin K ≃ F) {x y : Vec F K} (hx : x ∈ rs v k) (hy : y ∈ rs v k)
    (hne : x ≠ y) : (univ.filter fun i => x i = y i).card < k := by
  obtain ⟨p, hp, hpx⟩ := mem_rs.mp hx
  obtain ⟨q, hq, hqy⟩ := mem_rs.mp hy
  have hpq : p - q ≠ 0 := by
    intro h
    apply hne; funext i
    rw [hpx, hqy, sub_eq_zero.mp h]
  have hdeg : (p - q).degree < k := (degree_sub_le p q).trans_lt (max_lt hp hq)
  have he : (univ.filter fun i => x i = y i) = univ.filter fun i => (p - q).eval (v i) = 0 := by
    ext i; simp [hpx, hqy, sub_eq_zero]
  rw [he]
  refine (zeros_le v hpq).trans_lt ?_
  exact (natDegree_lt_iff_degree_lt hpq).mpr hdeg

/-- A codeword and a shifted codeword agree in at most `k` coordinates. -/
theorem agree_shift_le (v : Fin K ≃ F) {x y : Vec F K} (hx : x ∈ rs v k) (hy : y ∈ rs v k) :
    (univ.filter fun i => x i = y i + shift v k i).card ≤ k := by
  obtain ⟨p, hp, hpx⟩ := mem_rs.mp hx
  obtain ⟨q, hq, hqy⟩ := mem_rs.mp hy
  have hdeg : (p - q).degree < k := (degree_sub_le p q).trans_lt (max_lt hp hq)
  have hX : (X^k : F[X]).degree = (k : WithBot ℕ) := degree_X_pow k
  have h2 : (X^k - (p - q)).degree = (k : WithBot ℕ) := by
    rw [degree_sub_eq_left_of_degree_lt (by rw [hX]; exact hdeg), hX]
  have h3 : p - q - X^k = -(X^k - (p - q)) := by ring
  have hdeg3 : (p - q - X^k).degree = (k : WithBot ℕ) := by rw [h3, degree_neg, h2]
  have hr : (p - q - X^k).natDegree = k := natDegree_eq_of_degree_eq_some hdeg3
  have hne : p - q - X^k ≠ 0 := by
    intro h; rw [h, degree_zero] at hdeg3; exact WithBot.bot_ne_coe hdeg3
  have he : (univ.filter fun i => x i = y i + shift v k i) =
      univ.filter fun i => (p - q - X^k).eval (v i) = 0 := by
    ext i; simp [hpx, hqy, shift, sub_eq_zero, sub_sub, add_comm]
  rw [he]
  exact (zeros_le v hne).trans_eq hr

end HighRate
