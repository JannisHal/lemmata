module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Transfer

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The ordinary comparison pays for all products. The expensive
comparison uses the support rather than the rescaled values to
certify a small singleton whenever a pair is exceptional. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {k t n : ℕ} {b a' R τ σ μ u ε : ℝ} {f g : Finset V → ℝ} {w : Draw (Role k t) F}
    {J : Finset (Pos k t)} {D : Finset V} {L M : Family V}

lemma Light.mono (h : Light w f σ L) (hgf : ∀ X, g X ≤ f X) : Light w g σ L := by
  intro i j hi
  refine le_trans ?_ (h i j hi)
  apply ber_mono (by norm_num) (by norm_num)
  intro X _
  split
  · exact le_rfl
  · exact hgf _

omit [DecidableEq V] in
lemma supported_le (hf : ∀ X, f X ≤ 1) (ho : ∀ X, ¬ 0 < g X → f X = 0)
    (X : Finset V) : f X ≤ present g X := by
  by_cases hx : 0 < g X
  · rw [present,yes hx]; exact hf X
  rw [present,no hx,ho X hx]

variable [NeZero k]

theorem Control.ordinary (c : Control n w b f) (p : Prepared n w μ τ f)
    (hr : 1 ≤ R) (hr' : R ≤ fine (arity k t)) (ht : μ ≤ τ)
    (hb : ¬blocked (chart (arity k t) τ R F f) w)
    (hx : ¬bent (chart (arity k t) τ (fine (arity k t)) F f) w)
    (he : Light w (present f) τ (chart (arity k t) τ R F f)) :
    Score R w b f (80*n*arity k t*τ) := by
  have h := p.regular ((chart_buffer hr' ht).trans subset_union_left)
    ((chart_buffer le_rfl ht).trans subset_union_left) hb hx
  obtain ⟨D,hd⟩ := p.select c.nn subset_union_left p.calm.1 ht le_rfl
  have hl := he.mono (supported_le c.cap fun X hn => le_antisymm (le_of_not_gt hn) (c.nn X))
  have ha := hd.compare h c.nn (gain_zero c.zero) hl hr hr' (fine_one _) le_rfl
    (Subset.refl _) (Subset.refl _)
  have ht' := p.floor.trans ht
  refine (Score.of_gain (b := b) (f := f) hr (ha.score (by positivity)) c.pos
    (fun _ => rfl) (fun _ _ => le_rfl)).enlarge ?_
  linarith [mul_le_mul_of_nonneg_right c.size (show 0 ≤ (arity k t:ℝ)*τ by positivity)]

theorem Control.higher (c : Control n w b f) (p : Prepared n w μ τ f)
    (hn : 0 < n) (hp : (n:ℝ)^2 ≤ 2^(arity k t))
    (hr : 1 ≤ R) (hr' : R ≤ fine (arity k t)) (ht : μ ≤ τ) (hs : τ ≤ σ)
    (hu : 1 ≤ u) (hu' : u ≤ fine (arity k t))
    (hb : ¬blocked (top n (arity k t) σ R F f) w)
    (hx : ¬bent (top n (arity k t) σ u F f) w)
    (he : Light w (present f) σ (top n (arity k t) σ R F f))
    (hε : 0 ≤ ε) (hclose : factor u ≤ factor (fine (arity k t)) + ε) :
    Score R w b f (640*arity k t*σ + 72*ε) := by
  have hf := clip_chain n c.nn
  obtain ⟨l,hl,hb',ht'⟩ := choose_scale hn c.size hp
  have hl' := Nat.succ_le_succ hl
  let g := clipped n f (l+1)
  have hg : buffer (arity k t) μ F g ⊆ wall n (arity k t) μ F f :=
    fun _ h' => mem_union_right _ (mem_collect.mpr ⟨l+1,hl',h'⟩)
  have h := p.regular (top_wall hr' (ht.trans hs)) (top_wall hu' (ht.trans hs)) hb hx
  obtain ⟨D,hd⟩ := p.select (hf.nn _) hg (p.calm.2 _ hl') (ht.trans hs) hs
  have hh := he.mono (supported_le (hf.cap (l+1)) (clipped_off n c.nn _))
  have ha := hd.compare h (hf.nn _) (clipped_zero n c.nn c.zero _) hh hr hr' hu hu'
    (top_contains hl') (top_contains hl')
  have hs' := (p.floor.trans ht).trans hs
  have hscore := ha.refine_score (by positivity) (gain_cap w (hf.cap _)) (fine_one _) hε hclose
  have hv := scale_pos hn l
  have hpos := div_nonneg c.pos hv.le
  refine (Score.of_gain (b := b) (f := f) hr hscore hpos ?_ ?_).enlarge ?_
  · intro v
    exact gain_equal (fun X hx hh => scale_equal hn ht' (c.nn X) (c.cap X) (c.single v X hx hh))
  · intro _ _
    exact gain_compare (fun X _ _ => scale_bound hn c.pos l f X)
  · have hl := (div_le_iff₀ hv).mpr hb'
    linarith [mul_le_mul_of_nonneg_right hl (show 0 ≤ (arity k t:ℝ)*(80*σ) + 9*ε by positivity)]

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
