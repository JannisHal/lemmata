module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Tree
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

variable {I R : Type} [DecidableEq I] [Fintype I] [Fintype R]
  {W : Forms I R}

lemma Positive.diffuse (h : Positive W) {a : ℝ} (ha : 0 ≤ a) :
    Positive (diffuse a W) := by
  obtain ⟨B,_,he⟩ := h.root
  have hh : ((asBundle B).dampen (rho a)).form = PSD.diffuse a W := by
    funext w
    rw [Bundle.form,Bundle.slice_dampen,Frame.mass_dampen _ _ (rho_sq ha),
      show ((asBundle B).slice w).mass = W w from congrFun he w]
    rfl
  rw [← hh]
  exact Bundle.positive _

def Bundle.pad (F : Bundle I R) : Bundle I R where
  J := F.J ⊕ R
  inst := inferInstance
  atX x := stack (F.atX x) 0

lemma Bundle.pad_tail (F : Bundle I R) (w : Vec R) {a : ℝ}
    (ha : a^2 ≤ 1) (L : ℝ) (x : Cube I) :
    (F.pad.slice w).tail a L x = (F.slice w).tail a L x := by
  let k := fun f : Field I => ∑ U : Finset I,
      if (U.card : ℝ) ≤ L then 0 else (1-a^2)^U.card * partialNoise a U f x ^ 2
  have hz : k (fun _ => 0) = 0 := by simp [k,partialNoise,coeff,dot]
  rw [Frame.tail_sum _ _ _ ha,Frame.tail_sum _ _ _ ha]
  change (∑ j : F.J ⊕ R, k (fun y => stack (F.atX y) 0 w j)) =
    ∑ j : F.J, k (fun y => F.atX y w j)
  rw [Fintype.sum_sum_type]
  have hu (i : R) : k (fun y => stack (F.atX y) 0 w (Sum.inr i)) = 0 := by
    simpa [stack] using hz
  simp only [hu,sum_const_zero,add_zero]
  rfl

lemma correct (F : Bundle I R) {U : Forms I R} {γ : Field I} {δ b L : ℝ}
    (hU : Positive U) (hu : ∀ w x, F.form w x ≤ U w x)
    (hg : ∀ x, 0 ≤ γ x) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (he : ∀ w x, U w x - F.form w x ≤ δ * U w x + norm2 w * γ x)
    (hb : 0 ≤ b) (ht : ∀ w x, F.tail (rho b) L w x ≤ δ^2 * heat b (U w) x) :
    ∃ V : Bundle I R, (∀ w x, V.form w x ≤ U w x) ∧
      ∀ w x, heat b (U w) x - (V.cut (rho b) L).form w x ≤
        4*δ^2 * heat b (U w) x + norm2 w * ((17/δ) * heat b γ x) := by
  choose S hs hh using hU
  have ha (x) := correct_square (F.atX x) (hs x) (hg x) hδ hδ'
    (fun w => by rw [hh,← Bundle.form_eq]; exact hu w x)
    (fun w => by rw [hh,← Bundle.form_eq,mul_comm (γ x)]; exact he w x)
  choose A hA using ha
  let V : Bundle I R := ⟨F.J ⊕ R,inferInstance,A⟩
  have hv (w x) : V.form w x ≤ U w x := by
    rw [Bundle.form_eq,← hh x w]
    exact (hA x w).1
  refine ⟨V,hv,fun w x => ?_⟩
  let P := F.pad.slice w
  let f : P.J → Field I := (V.slice w).val
  have h1 (y) : U w y - V.form w y ≤ δ^2 * U w y + (norm2 w / δ) * γ y := by
    rw [← hh y w,Bundle.form_eq,show norm2 w / δ * γ y = γ y / δ * norm2 w by ring]
    exact (hA y w).2.1
  have h2 (y) : (P.diff f).mass y ≤ δ^2/2 * U w y + (8 * norm2 w / δ) * γ y := by
    rw [← hh y w,show 8 * norm2 w / δ * γ y = 8 * (γ y / δ) * norm2 w by ring]
    have hl := (hA y w).2.2
    rw [norm2_sum] at hl
    exact hl
  have hn := heat_mono hb h1 x
  have hd := heat_mono hb h2 x
  simp only [heat_add,heat_mul,heat_sub] at hn hd
  have hl := P.tail_diff (rho b) x (rho_sq hb) L f
  change heat b (V.form w) x - (V.cut (rho b) L).form w x ≤
    2*(F.pad.slice w).tail (rho b) L x + 2*heat b (P.diff f).mass x at hl
  rw [F.pad_tail _ (rho_sq hb)] at hl
  have ht' : (F.slice w).tail (rho b) L x ≤ δ^2*heat b (U w) x := ht w x
  simp only [div_eq_mul_inv] at hn hd ⊢
  linarith

end FixedHost.Rank.PSD
