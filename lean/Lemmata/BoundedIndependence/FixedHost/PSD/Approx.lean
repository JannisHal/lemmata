module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Fourth
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

open Split (span)
open Improve (big)

variable {I R X : Type} [DecidableEq I] [Fintype I] [Fintype R]

def entry (M : X → Mat R) (i j : R) := fun x => M x i j
def forms (M : Cube I → Mat R) : Forms I R := fun w x => quad (M x) w

omit [DecidableEq I] [Fintype I] in
lemma forms_pos {M : Cube I → Mat R} (h : ∀ x, (M x).PosSemidef) :
    Positive (forms M) := fun x => ⟨M x,h x,fun _ => rfl⟩

variable [DecidableEq R] {M : Cube I → Mat R}

lemma heat_entry (h : ∀ x, (M x).PosSemidef) (u : ℝ) (i j : R) (x : Cube I) :
    heat u (entry M i j) x = 1/2 * (heat u (forms M (basisVec i + basisVec j)) x -
      heat u (forms M (basisVec i)) x - heat u (forms M (basisVec j)) x) := by
  have he : entry M i j = fun y => 1/2 * (forms M (basisVec i + basisVec j) y -
      forms M (basisVec i) y - forms M (basisVec j) y) :=
    funext fun y => matrix_polar (h y).isHermitian i j
  rw [he,heat_mul,heat_sub,heat_sub]

lemma residual (h : ∀ x, (M x).PosSemidef) (u t : ℝ) (F : Bundle I R) (H : Field I)
    (he : ∀ w x, 0 ≤ heat u (forms M w) x - ((F.slice w).smoothed t).mass x ∧
        heat u (forms M w) x - ((F.slice w).smoothed t).mass x ≤ norm2 w * H x) (i j : R) :
    len (fun x => heat u (entry M i j) x - F.product (rho t) x i j) ≤ 3 * len H := by
  let L := fun w x => heat u (forms M w) x - ((F.slice w).smoothed t).mass x
  have hl (w) : len (L w) ≤ norm2 w * len H := by
    have hh := len_mono (fun x => (he w x).1) (fun x => (he w x).2)
    rwa [len_mul (norm2_nn w)] at hh
  have hp (x) : heat u (entry M i j) x - F.product (rho t) x i j =
      (1/2:ℝ)*(L (basisVec i+basisVec j) x - L (basisVec i) x - L (basisVec j) x) := by
    rw [heat_entry h,Bundle.product_polar]
    unfold L
    ring
  simp only [hp]
  refine (length_polar (L (basisVec i+basisVec j)) (L (basisVec i)) (L (basisVec j))).trans ?_
  have hs := mul_le_mul_of_nonneg_right (norm2_add (basisVec i) (basisVec j)) (len_nn H)
  have hi := hl (basisVec i)
  have hj := hl (basisVec j)
  simp only [basis_norm] at hi hj hs
  linarith [hl (basisVec i+basisVec j)]

def Approximation (M : Cube I → Mat R) (u : ℝ) (D : ℕ) (B : ℝ) : Prop :=
  ∃ P : Cube I → Mat R, (∀ x, (P x).PosSemidef) ∧
    (∀ i j, Degree D (entry P i j)) ∧
    ∀ i j, len (fun x => heat u (entry M i j) x - P x i j) ≤ B

lemma approx_large {u : ℝ} (hu : 0 < u) (D : ℕ)
    (hp : 1 ≤ 2*(speed u*D)) (hm : ∀ x, (M x).PosSemidef)
    {g : Field I} (hg : ∀ x, 0 ≤ g x) (hd : Dominates (forms M) g) :
    Approximation M u D (27 * exp (-(speed u*D)) * len g) := by
  obtain ⟨k,hk,hk'⟩ := span_exists _ hp
  obtain ⟨F,H,_,hl,hf,he⟩ := smooth_factor hu (forms_pos hm) hg hd k
  have hf' (i : R) : len (F.form (basisVec i)) ≤ exp (2*big*span k)*len g := by
    simpa only [basis_norm,mul_one] using hf (basisVec i)
  have hs : rho (u/16) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  obtain ⟨P,hP,hL,hE⟩ := fourth_matrix F (d := D/2) (D := D) (by omega) (rho_pos _) hs hf'
  refine ⟨P,hP,hL,fun i j => ?_⟩
  let C := fun x => F.product (rho (u/16)) x i j
  have hh : len (fun x => C x - P x i j) ≤ 24*exp (-span k)*len g := by
    refine (hE i j).trans ?_
    rw [← mul_assoc, mul_assoc (24:ℝ)]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (decay_fourth (rho_pos _) hs (rate_bounds hu hk)) (by norm_num)) (len_nn g)
  have hr : len (fun x => heat u (entry M i j) x - C x) ≤ 3*len H :=
    residual hm u (u/16) F H he i j
  have hz := (len_add (fun x => heat u (entry M i j) x - C x)
    (fun x => C x - P x i j)).trans (add_le_add hr hh)
  simp only [sub_add_sub_cancel] at hz
  have h1 : exp (-span k) ≤ exp (-(speed u*D)) := Real.exp_le_exp.mpr (by linarith)
  exact hz.trans (by linarith [mul_le_mul_of_nonneg_right h1 (len_nn g)])

lemma quad_basis (S : Mat R) (i : R) : quad S (basisVec i) = S i i := by
  simp [quad,basisVec]

lemma entry_le {S : Mat R} (h : S.PosSemidef) (i j : R) :
    2*|S i j| ≤ S i i + S j j := by
  have ha := quad_nn h (basisVec i + basisVec j)
  have hb := quad_nn h (basisVec i - basisVec j)
  rw [expand_sub h.isHermitian,quad_basis,quad_basis] at hb
  have he : basisVec i ⬝ᵥ (S *ᵥ basisVec j) = S i j := by simp [basisVec]
  rw [he] at hb
  have hc := matrix_polar h.isHermitian i j
  rw [quad_basis,quad_basis] at hc
  rcases le_total (S i j) 0 with ht|ht
  · rw [abs_of_nonpos ht]
    linarith
  · rw [abs_of_nonneg ht]
    linarith

lemma len_abs_le {f g : Field I} (h : ∀ x, |f x| ≤ g x) :
    len f ≤ len g := by
  have he := len_mono (fun x => abs_nonneg (f x)) h
  simpa only [len,square,sq_abs] using he

theorem positive_approx {u : ℝ} (hu : 0 < u) (D : ℕ) (hm : ∀ x, (M x).PosSemidef)
    {g : Field I} (hg : ∀ x, 0 ≤ g x) (hd : Dominates (forms M) g) :
    Approximation M u D (27 * exp (-(speed u*D)) * len g) := by
  by_cases hp : 1 ≤ 2*(speed u*D)
  · exact approx_large hu D hp hm hg hd
  refine ⟨fun _ => 0,fun _ => PosSemidef.zero,?_,?_⟩
  · intro i j
    funext x
    simp [entry,poly,coeff,dot]
  · intro i j
    simp only [Matrix.zero_apply,sub_zero]
    have hdiag (k : R) (x) : M x k k ≤ g x := by
      simpa only [forms,quad_basis,basis_norm,one_mul] using hd (basisVec k) x
    have hh : len (entry M i j) ≤ len g :=
      len_abs_le (fun x => by
        unfold entry
        linarith [entry_le (hm x) i j,hdiag i x,hdiag j x])
    exact (len_heat hu.le (entry M i j)).trans (hh.trans (le_mul_of_one_le_left (len_nn g)
      (by linarith [Real.add_one_le_exp (-(speed u*D))])))

end FixedHost.Rank.PSD
