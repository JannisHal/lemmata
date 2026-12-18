module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Sizes
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Unconditional bounds on LP inequality count and real SDP matrix
order. First the four-neighbor promise, then all symmetric binary
prices by restriction. Every sufficiently large size is covered.
-/

open Local

def OnFour : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R] (α : ℝ),
      1 ≤ α → α ≤ 10088/10000 →
        (LPOn (N := N) (Bounded 4) E R α → exp (c*N) ≤ Fintype.card R) ∧
        (SDPOn (N := N) (Bounded 4) E R α → exp (c*N) ≤ Fintype.card R)

namespace Layered

theorem with_lift {H : Type} [Group H] [Fintype H] {l g : ℕ}
    (A : Alphabet H g) (hl : l = steps) (hg : g = 100000) : OnFour := by
  classical
  let B := Fintype.card H
  let M := scale H l
  have hB : 0 < B := Fintype.card_pos
  have hp : 0 < l := by rw [hl]; decide
  have hM : 0 < M := by unfold M scale width; positivity
  have hgap : γ₄ < β₄ := by norm_num [γ₄,β₄]
  obtain ⟨c,hc,N₀,h₀⟩ := local_exponential_on (k := 2*(2*l)) hgap (fraction_pos hB hM)
  refine ⟨c,hc,max N₀ (threshold B M),?_⟩
  intro N hN E R _ _ _ α ha ha'
  obtain ⟨hN,hT⟩ := max_le_iff.mp hN
  obtain ⟨n,p,d,he,hn,hp',hpu,hd,hκ⟩ := sizes hB hM hT
  obtain ⟨ω,b,D,hω,hD,hG⟩ := family A hl hg he hn hp' hpu hd ha ha'
  exact h₀ N hN _ _ _ _ _ d hκ (translate_uniform hω b) (evaluate_uniform hω)
    D α hG (Bounded 4) (fun _ => hD _) E R

end Layered

theorem sparse_exponential :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R] (α : ℝ),
        1 ≤ α → α ≤ 10088/10000 →
          (LPOn (N := N) (Bounded 4) E R α → exp (c*N) ≤ Fintype.card R) ∧
          (SDPOn (N := N) (Bounded 4) E R α → exp (c*N) ≤ Fintype.card R) :=
  Layered.with_lift (Ball.alphabet 100000) rfl rfl

theorem exponential :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R] (α : ℝ),
        1 ≤ α → α ≤ 10088/10000 →
          (TourLP N E R α → exp (c*N) ≤ Fintype.card R) ∧
          (PSD.TourSDP N E R α → exp (c*N) ≤ Fintype.card R) := by
  obtain ⟨c,hc,N₀,h₀⟩ := sparse_exponential
  refine ⟨c,hc,N₀,?_⟩
  intro N hN E R _ _ _ α ha ha'
  obtain ⟨hl,hs⟩ := h₀ N hN E R α ha ha'
  exact ⟨fun P => hl (restrictLP _ P),fun P => hs (restrictSDP _ P)⟩

end FixedHost.Rank.Paired
