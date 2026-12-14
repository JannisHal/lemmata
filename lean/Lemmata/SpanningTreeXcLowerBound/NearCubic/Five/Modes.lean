module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Transfer

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
The same inequality is available in three ways. We use the original
precision on practically all products. The exceptional products can
spend a larger absolute error. Only a much smaller group of these
spends a larger relative error as well.
-/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {k n : ℕ} {b τ σ u ε : ℝ} {f : Finset V → ℝ} {w : Draw (Role k) F}
    {L M : Family V}

def top (n k : ℕ) (σ u : ℝ) (F : Finset V) (f : Finset V → ℝ) :=
  high F (clipped n f) (k+1) (4*k) σ u

def wall (n k : ℕ) (τ : ℝ) (F : Finset V) (f : Finset V → ℝ) :=
  wide k τ F f ∪ collect (k+1) (fun t => wide k τ F (clipped n f t))

lemma top_wall (h : u ≤ fine k) (ht : τ ≤ σ) (hs : 0 ≤ σ) :
    top n k σ u F f ⊆ wall n k τ F f := by
  intro D hd
  obtain ⟨t,ht',hh⟩ := mem_collect.mp hd
  exact mem_union_right _ (mem_collect.mpr ⟨t,ht',mem_union_left _
    (extra_subset (threshold_le _ ht hs) zero_lt_one h hh)⟩)

lemma top_subset (h : u ≤ fine k) : top n k σ u F f ⊆ top n k σ (fine k) F f :=
  high_subset h

structure Control (n : ℕ) (w : Draw (Role k) F) (b : ℝ) (f : Finset V → ℝ) : Prop where
  nn : ∀ X, 0 ≤ f X
  cap : ∀ X, f X ≤ 1
  pos : 0 ≤ b
  size : b ≤ n
  zero : atZero w f
  single : ∀ p, ∀ X ⊆ F, X ∩ core w = pattern w {p} → b*f X ≤ 3

def Protected (w : Draw (Role k) F) (f : Finset V → ℝ) (τ : ℝ) (L : Family V) :=
  ∀ i, special L i w → gain w (present f) {x i} ≤ τ

variable [NeZero k]

lemma Control.ordinary (p : Control n w b f)
    (h : Regular (thin k τ F f) (wide k τ F f) w)
    (ht : 0 ≤ τ) (he : Protected w f τ (thin k τ F f)) :
    Score w b f (4*n*k*τ) := by
  have hh (i) (hi : special (thin k τ F f) i w) : gain w f {x i} ≤ τ :=
    (gain_support w _ p.cap fun X hn => le_antisymm (le_of_not_gt hn) (p.nn X)).trans (he i hi)
  have h' := factor_score h p.nn ht (gain_zero p.zero) hh
  refine (Score.of_gain (b := b) (f := f) h' p.pos (fun _ => rfl) (fun _ _ => le_rfl)).enlarge ?_
  have hb := p.pos
  linarith [mul_le_mul_of_nonneg_right p.size (show 0 ≤ (k:ℝ)*τ by positivity),mul_nonneg hb ht]

lemma Control.higher (p : Control n w b f) (hn : 0 < n) (hp : (n:ℝ)^2 ≤ 2^k)
    (h : Regular (top n k σ u F f) (wall n k τ F f) w)
    (hu : 1 ≤ u) (hh : u ≤ fine k)
    (hts : τ ≤ σ) (hs : 0 ≤ σ) (he : Protected w f τ (top n k σ u F f))
    (hε : 0 ≤ ε) (hclose : 1+1/(50*u) ≤ mult k + ε) :
    Score w b f (5120*k*σ + 72*ε) := by
  obtain ⟨t,ht,hb,ht'⟩ := choose_scale hn p.size hp
  let g := clipped n f (t+1)
  have hsub : extra F g (4*k) (threshold (4*k) σ) 1 u ⊆ top n k σ u F f :=
    fun _ h' => mem_collect.mpr ⟨t+1,Nat.succ_le_succ ht,h'⟩
  have hm : wide k τ F g ⊆ wall n k τ F f :=
    fun _ h' => mem_union_right _ (mem_collect.mpr ⟨t+1,Nat.succ_le_succ ht,h'⟩)
  have hf := clip_chain n p.nn
  have hex (i) (hi : special (top n k σ u F f) i w) : gain w g {x i} ≤ 80*σ :=
    (gain_support w _ (hf.cap (t+1)) (clipped_off n p.nn _)).trans
      ((he i hi).trans (by linarith))
  have hh' := score_high h hu hh hsub hm (hf.nn _) (hf.cap _) hts hs
    (clipped_zero n p.nn p.zero _) hex hε hclose
  rw [add_assoc] at hh'
  have hv := scale_pos hn t
  have hpos := div_nonneg p.pos hv.le
  refine (Score.of_gain (b := b) (f := f) hh' hpos ?_ ?_).enlarge ?_
  · intro v
    exact gain_equal (fun X hx hh => scale_equal hn ht' (p.nn X) (p.cap X) (p.single v X hx hh))
  · intro _ _
    exact gain_compare (fun X _ _ => scale_bound hn p.pos t f X)
  · have hl := (div_le_iff₀ hv).mpr hb
    linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ 640*k*σ + 9*ε by positivity)]

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
