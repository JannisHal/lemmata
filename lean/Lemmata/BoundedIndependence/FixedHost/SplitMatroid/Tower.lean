module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.LevelsOfTower
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Given the evaluation-space hypotheses at each positive level, the
two-system oracle, linear-size upper bounds and exponential lower
bounds hold for the same padded matroids. This is a conditional
statement. It does not construct an algebraic function field.
-/
namespace Tower
variable {F : Type} [_root_.Field F] [Fintype F] {h D B N : ℕ} {b c : ℝ}

def Bounds (b c : ℝ) (M : Matroid (Fin N)) : Prop :=
  M.E = Set.univ ∧ UniformCaps M ∧
  Fintype.card (Rows (Fin N)) = 2*N + 2 ∧
  Nonempty (BaseLP M (Fin N → ℝ) (Rows (Fin N)) 2) ∧
  Nonempty (BaseSDP M (Fin N → ℝ) (Rows (Fin N)) 2) ∧
  ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (α : ℝ),
    1 ≤ α → α ≤ b →
    (BaseLP M P R α → exp (c*N) ≤ Fintype.card R) ∧
    (BaseSDP M P R α → exp (c*N) ≤ Fintype.card R)

def Decodes {m r a k : ℕ} (A : Nested F m r a k) (e : Grid m h ↪ Fin N)
    (σ : Cube (Fin h) ≃ F) : Prop :=
  ∀ (W : Finset (Fin N)) (first : Option (Vec F m × Vec F m))
    (second : Option (Vec F m)),
    Answer (A.spaces.First e σ W) first →
    (∀ z, first = some z → Answer (A.spaces.Second z) second) →
    (Spaces.pass (r := r) e σ W first second ↔ (A.matroid e σ).Indep W)

abbrev Level (F : Type) [_root_.Field F] (B v : ℕ) :=
  Nested F (B*v) (height B v) (4*v) (2*v)

theorem conditional (σ : Cube (Fin h) ≃ F) (hD : 1 < D) (hB : 0 < B)
    (hb : b*(1/2+3/B) < 1)
    (stage : ∀ t : ℕ, 0 < t → Level F B (D^t)) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∃ (t : ℕ) (ht : 0 < t) (e : Grid (B*D^t) h ↪ Fin N),
        unitRate D B h*N ≤ (D^t:ℕ) ∧ h ≤ D^t ∧
        Decodes (stage t ht) e σ ∧ Bounds b c ((stage t ht).matroid e σ) := by
  classical
  have hp : 0 < reserve B b := sub_pos.mpr hb
  obtain ⟨c,u,δ,hc,hu,_,hg,N₀,h₀⟩ :=
    Local.parameters (k := h) hp (unitRate_pos hD hB h)
  refine ⟨c,hc,max N₀ (D*step B h),?_⟩
  intro N hN
  obtain ⟨hN,hS⟩ := max_le_iff.mp hN
  obtain ⟨t,ht,hrate,⟨e⟩⟩ := grid hD hB hS
  let A := stage t ht
  have hcaps := A.caps e σ
  obtain ⟨hr,⟨L⟩⟩ := upper_two hcaps
  rw [Fintype.card_fin] at hr
  obtain ⟨hd,hsize⟩ := h₀ N hN (D^t) hrate
  refine ⟨t,ht,e,hrate,hd,(fun W _ _ h1 h2 => A.independence e σ W h1 h2),
    A.whole e σ,hcaps,hr,⟨L⟩,⟨L.toSDP⟩,?_⟩
  intro P R _ _ _ α hα hα'
  have ha := zero_le_one.trans hα
  obtain ⟨hL,hS⟩ := A.finite (P := P) (R := R) e σ ha (cost hB ha hα' _) hp hu hd hg
  exact ⟨fun L => hsize _ (hL L),fun S => hsize _ (hS S)⟩

end Tower

end FixedHost.Rank.SplitMatroid
