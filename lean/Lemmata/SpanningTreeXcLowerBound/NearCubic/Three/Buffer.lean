module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Gain

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! One auxiliary list for all scale choices at the small floor.
This bound allows the core length to exceed the logarithm of n. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {k t n : ℕ} {b a' R τ σ μ u ε : ℝ} {f g : Finset V → ℝ} {w : Draw (Role k t) F}
    {J : Finset (Pos k t)} {D : Finset V} {L M : Family V}

instance ne_arity [NeZero k] : NeZero (arity k t) := ⟨(arity_pos _ _).ne'⟩

def chart (m : ℕ) (μ R : ℝ) (F : Finset V) (f : Finset V → ℝ) :=
  extra F f m (threshold m μ) 1 R

def buffer (m : ℕ) (μ : ℝ) (F : Finset V) (f : Finset V → ℝ) :=
  chart m μ (fine m) F f ∪ extra F f m (threshold m μ) (width m) (fine m)

def top (n m : ℕ) (σ R : ℝ) (F : Finset V) (f : Finset V → ℝ) :=
  high F (clipped n f) (m+1) m σ R

def wall (n m : ℕ) (μ : ℝ) (F : Finset V) (f : Finset V → ℝ) :=
  buffer m μ F f ∪ collect (m+1) (fun l => buffer m μ F (clipped n f l))

def Silent (n m : ℕ) (μ τ : ℝ) (F I : Finset V) (f : Finset V → ℝ) :=
  quiet F I μ τ f ∧ ∀ l ≤ m+1, quiet F I μ τ (clipped n f l)

lemma chart_buffer (hr : R ≤ fine m) (hs : μ ≤ σ) :
    chart m σ R F f ⊆ buffer m μ F f :=
  (extra_subset (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (2:ℝ)^m))
    zero_lt_one hr).trans subset_union_left

lemma top_wall (hr : R ≤ fine m) (hs : μ ≤ σ) :
    top n m σ R F f ⊆ wall n m μ F f := by
  intro D hd
  obtain ⟨l,hl,hh⟩ := mem_collect.mp hd
  exact mem_union_right _ (mem_collect.mpr ⟨l,hl,chart_buffer hr hs hh⟩)

lemma top_contains {l : ℕ} (hl : l ≤ m+1) :
    chart m σ R F (clipped n f l) ⊆ top n m σ R F f :=
  fun _ h => mem_collect.mpr ⟨l,hl,h⟩

structure Prepared (n : ℕ) (w : Draw (Role k t) F) (μ τ : ℝ)
    (f : Finset V → ℝ) : Prop where
  inj : Function.Injective (value w)
  limited : ∃ X, Covers (core w) X (wall n (arity k t) μ F f)
  calm : Silent n (arity k t) μ τ F (core w) f
  floor : 0 ≤ μ

lemma Prepared.brief (h : Prepared n w μ τ f)
    (hl : L ⊆ wall n (arity k t) μ F f) : Brief L w := by
  obtain ⟨X,hx,he⟩ := h.limited
  exact fun E he' hs => (card_le_card (he E (hl he') hs)).trans hx

lemma Prepared.regular [NeZero k] (h : Prepared n w μ τ f)
    (hl : L ⊆ wall n (arity k t) μ F f) (hm : M ⊆ wall n (arity k t) μ F f)
    (hb : ¬blocked L w) (he : ¬bent M w) : Regular L M w :=
  ⟨h.inj,h.brief hl,h.brief hm,hb,he⟩

lemma Prepared.select [NeZero k] (h : Prepared n w μ τ f)
    (hg : ∀ W, 0 ≤ g W)
    (hl : buffer (arity k t) μ F g ⊆ wall n (arity k t) μ F f)
    (hq : quiet F (core w) μ τ g) (hs : μ ≤ σ) (ht : τ ≤ σ) :
    ∃ D, Stable F (core w) D (arity k t) (fine (arity k t)) σ g := by
  obtain ⟨X,hx⟩ := h.limited
  have hw := width_pos (arity k t)
  have hfit : (arity k t:ℝ)*width (arity k t) ≤ 1/2 := by
    have hh := width_mul (arity k t)
    push_cast at hh
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (arity k t)) hw.le]
  have hc : Calm F (core w) (arity k t) (width (arity k t)) (fine (arity k t)) μ τ g :=
    ⟨core_sub w,core_size h.inj,hw,width_le _,hfit,h.floor,hg,hq,
      X,cover_subset hx (subset_union_right.trans hl)⟩
  exact hc.choose (fine_one _) hs ht

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
