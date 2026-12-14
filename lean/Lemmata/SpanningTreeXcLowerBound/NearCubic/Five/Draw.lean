module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Use

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Two auxiliary uniform sets per branch, shared by all products.
Conditioning the mask affects only its first coordinate. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

structure Trial (V : Type) where
  mask : Finset V
  extraF : Finset V
  extraW : Finset V

def trial (N F W : Finset V) (a : ℕ) (g : Trial V → ℝ) :=
  ber N (7/8) (fun R => layer F (4*a) (fun J => layer W (4*a)
    (fun T => g ⟨R,J,T⟩)))

def Fits (N F W : Finset V) (a : ℕ) (u : Trial V) :=
  u.mask ⊆ N ∧ u.extraF ∈ F.powersetCard (4*a) ∧ u.extraW ∈ W.powersetCard (4*a)

variable {f g : Trial V → ℝ} {ι : Type} {α : ℝ}

lemma trial_mono (h : ∀ u, Fits N F W a u → f u ≤ g u) :
    trial N F W a f ≤ trial N F W a g :=
  ber_mono (by norm_num) (by norm_num) fun R hr =>
    layer_mono fun J hj => layer_mono fun T ht => h ⟨R,J,T⟩ ⟨hr,hj,ht⟩

lemma trial_nn (h : ∀ u, 0 ≤ f u) : 0 ≤ trial N F W a f :=
  ber_nonneg (by norm_num) (by norm_num) fun _ _ => layer_nonneg fun _ _ =>
    layer_nonneg fun _ _ => h _

lemma trial_add (N F W : Finset V) (a : ℕ) (f g : Trial V → ℝ) :
    trial N F W a (fun u => f u + g u) = trial N F W a f + trial N F W a g := by
  simp only [trial, layer_add, ber_plus]

lemma trial_scale (N F W : Finset V) (a : ℕ) (c : ℝ) (f : Trial V → ℝ) :
    trial N F W a (fun u => c*f u) = c*trial N F W a f := by
  simp only [trial, layer_scale, ber_scale]

lemma trial_sum (N F W : Finset V) (a : ℕ) (I : Finset ι) (f : ι → Trial V → ℝ) :
    trial N F W a (fun u => ∑ i ∈ I, f i u) = ∑ i ∈ I, trial N F W a (f i) := by
  induction I using Finset.induction_on with
  | empty => simp [trial,layer,ber]
  | @insert i I hi ih => simp only [sum_insert hi,trial_add,ih]

lemma trial_mask (N : Finset V) (hf : 4*a ≤ F.card) (hw : 4*a ≤ W.card)
    (f : Finset V → ℝ) :
    trial N F W a (fun u => f u.mask) = ber N (7/8) f := by
  simp only [trial,layer_const hw,layer_const hf]

lemma trial_pick (hf : 4*a ≤ F.card) (hw : 4*a ≤ W.card)
    (h : trial N F W a f < α) : ∃ u, Fits N F W a u ∧ f u < α := by
  obtain ⟨R,hr,he⟩ := ber_pick h
  obtain ⟨J,hj,hj'⟩ := below_mean F hf
    (fun J => layer W (4*a) (fun T => f ⟨R,J,T⟩))
  obtain ⟨T,ht,ht'⟩ := below_mean W hw (fun T => f ⟨R,J,T⟩)
  exact ⟨⟨R,J,T⟩,⟨hr,hj,ht⟩,ht'.trans_lt (hj'.trans_lt he)⟩

lemma trial_inflate (N F W : Finset V) (a : ℕ) (x y : V)
    (hf : ∀ u, 0 ≤ f u) :
    trial (maskGround N x y) F W a f ≤ 64*trial N F W a f :=
  mask_bound _ _ _ fun _ => layer_nonneg fun _ _ => layer_nonneg fun _ _ => hf _

lemma trial_swap (N F W : Finset V) (a : ℕ)
    (f : Finset V → Trial V → ℝ) :
    layer F a (fun C => trial N F W a (f C)) =
      ber N (7/8) (fun R => samples F W a (fun C J T => f C ⟨R,J,T⟩)) := by
  unfold trial samples layer ber
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro R _
  rw [← mul_sum,mul_div_assoc]

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
