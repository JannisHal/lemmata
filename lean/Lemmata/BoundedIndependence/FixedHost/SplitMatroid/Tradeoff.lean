module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Power
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Simultaneous minimum-cost bounds. A single matroid works even when
the desired approximation ratio is chosen after seeing it.
-/
open Power
variable {E X Y : Type} [DecidableEq E] [Fintype E] {m h r d N : ℕ}
    {M : Matroid E} {e : Grid m h ↪ E}
    {φ : X → Cube (Bits m h)} {ψ : Y → Cube (Bits m h)} {κ c α : ℝ}

def Tradeoff (c : ℝ) (N : ℕ) (M : Matroid E) : Prop :=
  ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R] (α : ℝ), 1 ≤ α →
    (MinLP M P R α → target c N α ≤ prefactor (Fintype.card R) α) ∧
    (MinSDP M P R α → target c N α ≤ prefactor (Fintype.card R) α)

theorem CapsOn.tradeoff [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (H : CapsOn M e φ ψ r) (hm : 0 < m) (hr : 4*r ≤ 3*m)
    (hφ : UniformTo φ (2*d)) (hψ : UniformTo ψ (2*d))
    (hκ : 0 < κ) (hd : κ*N ≤ d) (hh : h ≤ d) :
    Tradeoff (coefficient h κ) N M := by
  intro P R _ _ _ a ha
  obtain ⟨hu,_,hg⟩ := time h ha
  have hp : 0 < a := by linarith
  obtain ⟨hL,hS⟩ := H.finite (P := P) (R := R) hm hp (Power.gap ha hr)
    hφ hψ (by positivity) hu hh hg
  exact ⟨fun L => combine ha hκ hd (hL L), fun S => combine ha hκ hd (hS S)⟩

namespace Good
variable {t n : ℕ}

lemma ratio_three (ht : 3 ≤ t) (n : ℕ) : 4*limit t n ≤ 3*length t n := by
  have h := Nat.mul_le_mul_right n ht
  unfold limit length
  nlinarith

theorem tradeoff {A : Family (length t n) (width t)} (G : Good A (2*n) (overlap n))
    (e : Grid (length t n) (width t) ↪ Fin N) (ht : 3 ≤ t) (hn : 0 < n)
    (hd : rate t*N ≤ n) (hh : width t ≤ n) :
    Tradeoff (coefficient (width t) (rate t)) N
      (G.matroid e (dims ht hn).2.1 (dims ht hn).2.2.1) :=
  (G.cap_bound e (dims ht hn).2.1 (dims ht hn).2.2.1).tradeoff (dims ht hn).1
    (ratio_three ht n) G.uniform_low G.uniform_high (rate_pos ht) hd hh

end Good

namespace Tower
variable {F : Type} [_root_.Field F] {v B : ℕ}

lemma ratio_three (hB : 15 ≤ B) (v : ℕ) : 4*height B v ≤ 3*(B*v) := by
  have hh := Nat.mul_le_mul_right v hB
  unfold height
  omega

theorem tradeoff (A : Level F B v) [Fintype A.code]
    (e : Grid (B*v) h ↪ Fin N) (σ : Cube (Fin h) ≃ F)
    (hB : 15 ≤ B) (hκ : 0 < κ) (hd : κ*N ≤ v) (hh : h ≤ v) :
    Tradeoff (coefficient h κ) N (A.matroid e σ) := by
  have hm : 0 < B*v := by have := A.short; omega
  exact (A.cap_bound e σ).tradeoff hm (ratio_three hB v)
    (A.project.uniform σ 0) (A.project.uniform σ A.shift) hκ hd hh

end Tower

end FixedHost.Rank.SplitMatroid
