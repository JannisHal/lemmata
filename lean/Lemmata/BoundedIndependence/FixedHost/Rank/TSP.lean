module

public import Lemmata.BoundedIndependence.FixedHost.Rank.RandomHost
public import Lemmata.BoundedIndependence.FixedHost.Rank.LP
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-!
The common LP interface, following parameterization of any free equations.
There is one point per tour and one affine cost per metric. The approximation
requirement can be expressed without defining an infimum or minimizing an LP.
-/
noncomputable section
namespace FixedHost.Rank
open Finset
variable {E R : Type} [AddCommGroup E] [Module ℝ E] {N : ℕ} {α : ℝ}

structure TourLP (N : ℕ) (E R : Type) [AddCommGroup E] [Module ℝ E] (α : ℝ) where
  H : R → Form E
  point : Circuit (Fin N) → E
  cost : Pricing (Fin N) → Form E
  feasible : ∀ C, Feasible H (point C)
  exact_on : ∀ D C, 2 * (cost D).atPt (point C) = (C.twiceCost D : ℝ)
  guarantee : ∀ D p, Feasible H p →
    ∃ C : Circuit (Fin N), (C.twiceCost D : ℝ) ≤ 2*α*(cost D).atPt p

def Form.shift (g : Form E) (N m : ℕ) (η : ℝ) : Form E where
  lin := (m:ℝ)⁻¹ • g.lin
  offset := (g.offset-N)/m - η

lemma Form.shift_value (g : Form E) (N m : ℕ) (η : ℝ) (p : E) :
    (g.shift N m η).atPt p = (g.atPt p - N)/m - η := by
  simp only [shift,atPt,LinearMap.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

lemma TourLP.bound (P : TourLP N E R α) (ha : 1 ≤ α) (ha' : α ≤ 10034/10000)
    (n : ℕ) (D : Pricing (Fin N))
    (h : ∀ C : Circuit (Fin N), 2*10034*(10000*N+3000*n) ≤
          10000*10000*C.twiceCost D) (p : E) (hp : Feasible P.H p) :
    (N:ℝ) + 3000*n/10000 ≤ (P.cost D).atPt p := by
  obtain ⟨C,hC⟩ := P.guarantee D p hp
  have hn : (0:ℝ) ≤ C.twiceCost D := Nat.cast_nonneg _
  have hpos : 0 ≤ (P.cost D).atPt p :=
    nonneg_of_mul_nonneg_right (hn.trans hC) (by linarith : 0 < 2*α)
  have he : (2:ℝ)*10034*(10000*N+3000*n) ≤ 10000*10000*C.twiceCost D := by
    exact_mod_cast h C
  have hu := mul_le_mul_of_nonneg_right ha' hpos
  linarith

/-- Quantitative LP bound for every number of cities above the arithmetic
    threshold. The two remaining hypotheses are visible in the statement:
    a short-dependency-free host and positive polynomial approximation. -/
theorem conditional_tsp [Fintype R] (P : TourLP N E R α)
    (ha : 1 ≤ α) (ha' : α ≤ 10034/10000)
    (hN : 81003002 ≤ N) (n : ℕ) (hn : n = (N-2)/81003)
    (S : Fin (3000*n) → Finset (Fin (3*n))) (ht : ∀ j, (S j).card = 3)
    {d : ℕ} (hd : 1 ≤ d) (hu : IndependentTo S (2*d))
    {ε : ℝ} (he : 0 ≤ ε)
    (h : PositiveApprox (Fin (3000*n)) d (1-1/10000/2) ε) :
    1 ≤ 40000 * ε * (Fintype.card R + 1 : ℝ) := by
  have hmn : 0 < 3000*n := by omega
  let _ : Nonempty (Fin (3000*n)) := ⟨⟨0,hmn⟩⟩
  have hm : (0:ℝ) < 3000*n := by exact_mod_cast hmn
  obtain ⟨b,D,tour,hex,hgap⟩ := all_sizes N hN n hn S ht
  let M := fun x y => (crossWeight S b x y : ℝ)/Fintype.card (Fin (3000*n)) - 1/10000
  let Q : AffineLP M E R := {
    H := P.H
    point := fun y => P.point (tour y)
    objective := fun x => (P.cost (D x)).shift N (3000*n) (1/10000)
    feasible := fun y => P.feasible _
    exact_on := by
      intro x y
      have hh := P.exact_on (D x) (tour y)
      rw [hex] at hh
      push_cast at hh
      have ht' : (P.cost (D x)).atPt (P.point (tour y)) - N = (crossWeight S b x y : ℝ) :=
        by linarith
      rw [Form.shift_value,ht']
      simp only [M,Fintype.card_fin]
    valid := by
      intro x p hp
      rw [Form.shift_value,sub_nonneg]
      push_cast
      rw [le_div_iff₀ hm]
      have hp' := P.bound ha ha' n (D x) (hgap x) p hp
      linarith
  }
  have hb := single_coset hu b le_rfl hd (by norm_num : (0:ℝ) ≤ 1/10000)
    (by norm_num) he h Q.factor
  rw [Fintype.card_option,Nat.cast_add,Nat.cast_one] at hb
  linarith

/-- End-to-end LP lower bound at every sufficiently large size, conditional
    only on a scalar approximation inequality on the full Boolean cube. -/
theorem common_lp [Fintype R] (P : TourLP N E R α)
    (ha : 1 ≤ α) (ha' : α ≤ 10034/10000)
    (n d : ℕ) (hn : n = (N-2)/81003) (hd : 1 ≤ d) (hdn : 10000000000*d ≤ n)
    {ε : ℝ} (he : 0 ≤ ε)
    (h : PositiveApprox (Fin (3000*n)) d (1-1/10000/2) ε) :
    1 ≤ 40000 * ε * (Fintype.card R + 1 : ℝ) := by
  obtain ⟨S,hS,hi⟩ := supply (by omega) hdn
  exact conditional_tsp P ha ha' (by omega) n hn S hS hd hi he h

end FixedHost.Rank
