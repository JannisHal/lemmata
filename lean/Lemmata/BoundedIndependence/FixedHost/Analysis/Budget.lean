module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.SplitRate
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

variable {I : Type} [DecidableEq I] [Fintype I]

open Real (exp)

namespace Split

/-!
A partial square factorization with separate pointwise and L² allowances.
The pointwise allowance measures early exits. Deep leaves are paid for
using the contraction of the total L² norm.
-/
def Fits (a L : ℝ) (n : ℕ) (U D : Field I) (B : ℝ) : Prop :=
  ∃ (F : Frame I) (γ : Field I), (∀ x, 0 ≤ γ x) ∧ len γ ≤ B ∧
    Smooth F a L (fun x => n * U x) ∧ (∀ x, F.mass x ≤ U x) ∧
    ∀ x, U x - F.mass x ≤ D x + γ x

variable {a L B C : ℝ} {n : ℕ} {U V D E : Field I}

lemma Fits.relax (h : Fits a L n U D B) (hd : ∀ x, D x ≤ E x) (hb : B ≤ C) :
    Fits a L n U E C := by
  obtain ⟨F,γ,hγ,hl,hs,hm,he⟩ := h
  exact ⟨F,γ,hγ,hl.trans hb,hs,hm,fun x => (he x).trans (add_le_add (hd x) le_rfl)⟩

lemma Fits.plus (h : Fits a L n U D B) (h' : Fits a L n V E C) :
    Fits a L n (fun x => U x + V x) (fun x => D x + E x) (B+C) := by
  obtain ⟨F,γ,hγ,hl,hs,hm,he⟩ := h
  obtain ⟨G,δ,hδ,hl',hs',hm',he'⟩ := h'
  refine ⟨F.join G,fun x => γ x + δ x,fun x => add_nonneg (hγ x) (hδ x),
    (len_add _ _).trans (add_le_add hl hl'),?_,?_,?_⟩
  · simp only [mul_add]
    exact hs.plus hs'
  · intro x
    rw [Frame.mass_join]
    exact add_le_add (hm x) (hm' x)
  · intro x
    rw [Frame.mass_join]
    linarith [he x,he' x]

lemma Fits.done (ha : 0 ≤ a) (h : Fits a L n V D B) {F : Frame I}
    (hs : Smooth F a L U) (hu : ∀ x, F.mass x + V x = U x) :
    Fits a L (n+1) U D B := by
  obtain ⟨G,γ,hγ,hl,hg,hm,he⟩ := h
  refine ⟨F.join G,γ,hγ,hl,?_,?_,?_⟩
  · have hv (x) : 0 ≤ V x := (G.mass_nn x).trans (hm x)
    refine (hs.plus hg).widen ?_ ha le_rfl le_rfl ?_
    · intro x
      exact add_nonneg (by linarith [hu x,hv x,F.mass_nn x])
        (mul_nonneg (Nat.cast_nonneg _) (hv x))
    · intro x
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left (show V x ≤ U x by linarith [hu x,F.mass_nn x])
          (Nat.cast_nonneg (α := ℝ) n)]
  · intro x
    rw [Frame.mass_join]
    linarith [hu x,hm x]
  · intro x
    rw [Frame.mass_join]
    linarith [hu x,he x]

lemma Fits.empty (hu : ∀ x, 0 ≤ U x) (γ : Field I) (hγ : ∀ x, 0 ≤ γ x)
    (hl : len γ ≤ B) (he : ∀ x, U x ≤ D x + γ x) : Fits a L n U D B := by
  let F : Frame I := Frame.single (fun _ => 0)
  have heq : F.mass = (fun _ => 0) := by funext x; simp [F]
  refine ⟨F,γ,hγ,hl,?_,by rw [heq]; exact hu,by simpa only [heq,sub_zero] using he⟩
  intro b hb h hh hh' x
  have hh0 : F.bump (rho b) (1-rho b^2+2*a*h) x = 0 := by
    simp [F,Frame.bump_single,energy_sum,partialNoise,coeff,dot]
  rw [hh0]
  exact mul_nonneg (Real.exp_pos _).le (heat_nn hb
    (fun y => mul_nonneg (Nat.cast_nonneg _) (hu y)) x)

lemma len_zero : len (fun _ : Cube I => 0) = 0 := by simp [len,square]

end Split
end FixedHost.Rank
