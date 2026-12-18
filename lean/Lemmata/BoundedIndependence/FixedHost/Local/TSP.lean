module

public import Lemmata.BoundedIndependence.FixedHost.Local.Restricted
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Local
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Transfer through arbitrary local changes of the prices. Completeness
requires only the existence of an inexpensive tour for each yes input.
Nothing asks how such a tour behaves at a different input.
-/

variable {I X Y E R : Type} [DecidableEq I] [Fintype I] [Fintype X] [Fintype Y]
  [Nonempty X] [Nonempty Y] [AddCommGroup E] [Module ℝ E] [Fintype R]
  {N d t k : ℕ} {u δ α β γ : ℝ} {D : Cube I → Pricing (Fin N)}
  {φ : X → Cube I} {ψ : Y → Cube I}

structure TourGap (D : Cube I → Pricing (Fin N)) (φ : X → Cube I) (ψ : Y → Cube I)
    (k : ℕ) (α β γ : ℝ) : Prop where
  positive : 0 < N
  factor : 1 ≤ α
  threshold : 1 ≤ β
  locality : LocalPrices k D
  no : ∀ x, ∀ C : Circuit (Fin N), 2*N*α*β ≤ (C.twiceCost (D (φ x)) : ℝ)
  yes : ∀ y, ∃ C : Circuit (Fin N), (C.twiceCost (D (ψ y)) : ℝ) ≤ 2*N*γ

namespace TourGap

omit [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] in
lemma charge (h : TourGap D φ ψ k α β γ) (x : X) (a : ℝ)
    (hc : ∃ C : Circuit (Fin N), (C.twiceCost (D (φ x)) : ℝ) ≤ 2 * α * a) :
    0 ≤ (N:ℝ)⁻¹ * a - β := by
  obtain ⟨C,hC⟩ := hc
  rw [sub_nonneg,le_inv_mul_iff₀ (by exact_mod_cast h.positive : 0 < (N:ℝ))]
  have ha : 0 < 2*α := by linarith [h.factor]
  exact le_of_mul_le_mul_left (by linarith [h.no x C]) ha

def normalize (N : ℕ) (β : ℝ) (g : Form E) : Form E where
  lin := (N:ℝ)⁻¹ • g.lin
  offset := (N:ℝ)⁻¹ * g.offset - β

lemma eval (N : ℕ) (β : ℝ) (g : Form E) (p : E) :
    (normalize N β g).atPt p = (N:ℝ)⁻¹ * g.atPt p - β := by
  simp [normalize,Form.atPt,mul_add,add_sub_assoc]

omit [Fintype I] [DecidableEq I] in
lemma price {C : Circuit (Fin N)} {x : Cube I}
    {g : Form E} {p : E} (he : 2 * g.atPt p = (C.twiceCost (D x) : ℝ)) :
    (normalize N β g).atPt p = slack D β C x := by
  rw [eval,slack,← he,mul_inv]
  ring

omit [Nonempty X] [Fintype X] in
lemma witness (h : TourGap D φ ψ k α β γ)
    (hu : 0 ≤ u) (hk : k ≤ d) (hgap : γ + k*u + δ ≤ β) :
    ∃ C : Y → Circuit (Fin N), Witness φ ψ
      (fun x y => slack D β (C y) (φ x)) d u δ := by
  choose C hC using h.yes
  refine ⟨C,witness_of_budget (fun y => slack D β (C y))
    (fun y => h.locality.slack_budget h.positive β (C y)) hk hu
    (c := γ-β) (fun x y => slack_max h.positive h.threshold (C y) (φ x)) ?_ ?_⟩
  · exact expect_le univ_nonempty fun y _ => slack_le h.positive (C y) (ψ y) (hC y)
  · linarith

theorem lp_on (h : TourGap D φ ψ k α β γ)
    (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (hd : 2*d ≤ t)
    (hu : 0 < u) (hk : k ≤ d) (hgap : γ + k*u + δ ≤ β)
    {Q : Pricing (Fin N) → Prop} (hq : ∀ x, Q (D (φ x))) (P : LPOn Q E R α) :
    δ * exp (speed u*d) ≤ 18 * (Fintype.card R + 1 : ℝ) := by
  obtain ⟨C,hC⟩ := h.witness hu.le hk hgap
  exact hC.lp hφ hψ hd hu (E := E) {
    H := P.H
    point := fun y => P.point (C y)
    objective := fun x => normalize N β (P.cost ⟨D (φ x),hq x⟩)
    feasible := fun _ => P.feasible _
    exact_on := fun x y => price (P.exact_on ⟨D (φ x),hq x⟩ _)
    valid := fun x p hp => by
      rw [eval]
      exact h.charge x _ (P.guarantee ⟨D (φ x),hq x⟩ _ hp)
  }

theorem sdp_on (h : TourGap D φ ψ k α β γ)
    (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (hd : 2*d ≤ t)
    (hu : 0 < u) (hk : k ≤ d) (hgap : γ + k*u + δ ≤ β)
    {Q : Pricing (Fin N) → Prop} (hq : ∀ x, Q (D (φ x))) (P : SDPOn Q E R α) :
    δ * exp (speed u*d) ≤ 54 * (Fintype.card R + 1 : ℝ)^2 := by
  obtain ⟨C,hC⟩ := h.witness hu.le hk hgap
  exact hC.sdp hφ hψ hd hu (E := E) {
    pencil := P.pencil
    point := fun y => P.point (C y)
    objective := fun x => normalize N β (P.cost ⟨D (φ x),hq x⟩)
    feasible := fun _ => P.feasible _
    exact_on := fun x y => price (P.exact_on ⟨D (φ x),hq x⟩ _)
    valid := fun x p hp => by
      rw [eval]
      exact h.charge x _ (P.guarantee ⟨D (φ x),hq x⟩ _ hp)
  }

theorem lp (h : TourGap D φ ψ k α β γ)
    (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (hd : 2*d ≤ t)
    (hu : 0 < u) (hk : k ≤ d) (hgap : γ + k*u + δ ≤ β) (P : TourLP N E R α) :
    δ * exp (speed u*d) ≤ 18 * (Fintype.card R + 1 : ℝ) :=
  h.lp_on hφ hψ hd hu hk hgap (Q := fun _ => True) (fun _ => trivial)
    (restrictLP _ P)

theorem sdp (h : TourGap D φ ψ k α β γ)
    (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (hd : 2*d ≤ t)
    (hu : 0 < u) (hk : k ≤ d) (hgap : γ + k*u + δ ≤ β) (P : PSD.TourSDP N E R α) :
    δ * exp (speed u*d) ≤ 54 * (Fintype.card R + 1 : ℝ)^2 :=
  h.sdp_on hφ hψ hd hu hk hgap (Q := fun _ => True) (fun _ => trivial)
    (restrictSDP _ P)

end TourGap

end FixedHost.Rank.Local
