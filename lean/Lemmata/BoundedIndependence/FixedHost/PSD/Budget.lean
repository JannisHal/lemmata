module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Variance
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

/-! Each node returns one factor and one nonnegative error function,
shared across all directions. -/

variable {I R : Type} [DecidableEq I] [Fintype I] [Fintype R]

def Fits (a L : ℝ) (n : ℕ) (U D : Forms I R) (B : ℝ) : Prop :=
  ∃ (F : Bundle I R) (γ : Field I), (∀ x, 0 ≤ γ x) ∧ len γ ≤ B ∧
    (∀ v, Smooth (F.slice v) a L (fun x => n * U v x)) ∧
    (∀ v x, F.form v x ≤ U v x) ∧
    ∀ v x, U v x - F.form v x ≤ D v x + norm2 v * γ x

variable {a L B C : ℝ} {n : ℕ} {U V D E : Forms I R}

lemma Fits.relax (h : Fits a L n U D B) (hd : ∀ v x, D v x ≤ E v x) (hb : B ≤ C) :
    Fits a L n U E C := by
  obtain ⟨F,γ,hγ,hl,hs,hm,he⟩ := h
  exact ⟨F,γ,hγ,hl.trans hb,hs,hm,fun v x => (he v x).trans (add_le_add (hd v x) le_rfl)⟩

lemma Fits.plus (h : Fits a L n U D B) (h' : Fits a L n V E C) :
    Fits a L n (fun v x => U v x + V v x) (fun v x => D v x + E v x) (B+C) := by
  obtain ⟨F,γ,hγ,hl,hs,hm,he⟩ := h
  obtain ⟨G,δ,hδ,hl',hs',hm',he'⟩ := h'
  refine ⟨F.join G,fun x => γ x + δ x,fun x => add_nonneg (hγ x) (hδ x),
    (len_add _ _).trans (add_le_add hl hl'),?_,?_,?_⟩
  · intro v
    simp only [Bundle.slice_join,mul_add]
    exact (hs v).plus (hs' v)
  · intro v x
    rw [Bundle.form_join]
    exact add_le_add (hm v x) (hm' v x)
  · intro v x
    rw [Bundle.form_join]
    linarith [he v x,he' v x]

lemma Fits.done (ha : 0 ≤ a) (h : Fits a L n V D B) {F : Bundle I R}
    (hs : ∀ v, Smooth (F.slice v) a L (U v)) (hu : ∀ v x, F.form v x + V v x = U v x) :
    Fits a L (n+1) U D B := by
  obtain ⟨G,γ,hγ,hl,hg,hm,he⟩ := h
  refine ⟨F.join G,γ,hγ,hl,?_,?_,?_⟩
  · intro v
    rw [Bundle.slice_join]
    have hv (x) : 0 ≤ V v x := (G.positive.nn v x).trans (hm v x)
    refine ((hs v).plus (hg v)).widen ?_ ha le_rfl le_rfl ?_
    · intro x
      exact add_nonneg (by linarith [hu v x,hv x,F.positive.nn v x])
        (mul_nonneg (Nat.cast_nonneg _) (hv x))
    · intro x
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (show V v x ≤ U v x by linarith [hu v x,F.positive.nn v x])
          (Nat.cast_nonneg (α := ℝ) n)]
  · intro v x
    rw [Bundle.form_join]
    linarith [hu v x,hm v x]
  · intro v x
    rw [Bundle.form_join]
    linarith [hu v x,he v x]

lemma Fits.empty (hu : ∀ v x, 0 ≤ U v x) (γ : Field I) (hγ : ∀ x, 0 ≤ γ x)
    (hl : len γ ≤ B) (he : ∀ v x, U v x ≤ D v x + norm2 v*γ x) : Fits a L n U D B := by
  let F := Bundle.nil I R
  have heq (v) : F.form v = (fun _ => 0) := by
    funext x
    simp [F,Bundle.form,Bundle.slice_nil]
  refine ⟨F,γ,hγ,hl,?_,fun v => by rw [heq]; exact hu v,?_⟩
  · intro v b hb h hh hh' x
    have hh0 : (F.slice v).bump (rho b) (1-rho b^2+2*a*h) x = 0 := by
      simp [F,Bundle.slice_nil,Frame.bump_single,energy_sum,partialNoise,coeff,dot]
    rw [hh0]
    exact mul_nonneg (Real.exp_pos _).le (heat_nn hb
      (fun y => mul_nonneg (Nat.cast_nonneg _) (hu v y)) x)
  · simpa only [heq,sub_zero] using he

end FixedHost.Rank.PSD
