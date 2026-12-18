module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Model
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Transfer through the prices of the selected tours. This controls
neither the diameter nor the price locality of pairs that all the
selected tours omit.
-/
open Local
variable {I V P R X Y : Type} [DecidableEq I] [Fintype I] [Fintype V] [Nonempty V]
    [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [AddCommGroup P] [Module ℝ P] [Fintype R]
    {D : Cube I → Distance V} {φ : X → Cube I} {ψ : Y → Cube I}
    {α β γ M u δ κ : ℝ} {k d : ℕ}

namespace Gap

omit [Fintype X] [Nonempty X] in
lemma witness (h : Gap D φ ψ k α β γ M) (hu : 0 < u) (hk : k ≤ d)
    (hg : γ/M+k*u+δ ≤ β/M) :
    ∃ C : Y → Circuit V, Witness φ ψ
      (fun x y => extend D M β (C y) (φ x)) d u δ := by
  choose C hC using h.yes
  refine ⟨C,witness_of_budget (fun y => extend D M β (C y))
    (fun y => (hC y).1.budget h.positive β) hk hu.le (c := γ/M-β/M)
    (fun x y => (hC y).1.one h.positive h.threshold _) ?_ ?_⟩
  · exact expect_le univ_nonempty fun y _ => own h.positive (hC y).2
  · linarith

theorem finite (h : Gap D φ ψ k α β γ M)
    (hφ : UniformTo φ (2*d)) (hψ : UniformTo ψ (2*d)) (hu : 0 < u) (hk : k ≤ d)
    (hg : γ/M+k*u+δ ≤ β/M) :
    (LP (D ∘ φ) P R α → δ*exp (speed u*d) ≤ 54*(Fintype.card R + 1:ℝ)^2) ∧
    (SDP (D ∘ φ) P R α → δ*exp (speed u*d) ≤ 54*(Fintype.card R + 1:ℝ)^2) := by
  obtain ⟨C,hC⟩ := h.witness hu hk hg
  constructor
  · intro F
    exact (hC.lp hφ hψ le_rfl hu (E := P) {
      H := F.H
      point y := F.data.point (C y)
      objective x := objective V M β (F.data.price x)
      feasible _ := F.data.feasible _
      exact_on x y := column F.data x (C y)
      valid := h.valid F.data
    }).trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card R)])
  · intro F
    exact hC.sdp hφ hψ le_rfl hu (E := P) {
      pencil := F.pencil
      point y := F.data.point (C y)
      objective x := objective V M β (F.data.price x)
      feasible _ := F.data.feasible _
      exact_on x y := column F.data x (C y)
      valid := h.valid F.data
    }

end Gap

theorem exponential (k : ℕ) (hgap : γ < β) (hM : 0 < M) (hκ : 0 < κ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
    ∀ (I V X Y P R : Type) [DecidableEq I] [Fintype I] [Fintype V] [Nonempty V]
      [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [AddCommGroup P] [Module ℝ P]
      [Fintype R] (α : ℝ) (d : ℕ) (D : Cube I → Distance V)
      (φ : X → Cube I) (ψ : Y → Cube I), N₀ ≤ Fintype.card V → κ*Fintype.card V ≤ d →
      UniformTo φ (2*d) → UniformTo ψ (2*d) → Gap D φ ψ k α β γ M →
        (LP (D ∘ φ) P R α → exp (c*Fintype.card V) ≤ Fintype.card R) ∧
        (SDP (D ∘ φ) P R α → exp (c*Fintype.card V) ≤ Fintype.card R) := by
  obtain ⟨c,u,δ,hc,hu,_,hg,N₀,h₀⟩ := Local.parameters (k := k)
    (div_lt_div_of_pos_right hgap hM) hκ
  refine ⟨c,hc,N₀,?_⟩
  intro I V X Y P R _ _ _ _ _ _ _ _ _ _ _ α d D φ ψ hn hd hφ hψ h
  obtain ⟨hk,hs⟩ := h₀ _ hn d hd
  obtain ⟨hL,hS⟩ := h.finite (P := P) (R := R) hφ hψ hu hk hg
  exact ⟨fun F => hs _ (hL F),fun F => hs _ (hS F)⟩

end FixedHost.Rank.Graphic
