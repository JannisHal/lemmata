module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Homogeneous
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

/-! A common spectrahedral formulation after parameterizing all affine
equalities. The size is the number of rows of the positive semidefinite
constraint. Cost functions and the points encoding tours may be arbitrary
subject to exact values and the approximation guarantee. -/
variable {E R : Type} [AddCommGroup E] [Module ℝ E] {N : ℕ} {α : ℝ}

structure TourSDP (N : ℕ) (E R : Type) [AddCommGroup E] [Module ℝ E] (α : ℝ) where
  pencil : Pencil E R
  point : Circuit (Fin N) → E
  cost : Pricing (Fin N) → Form E
  feasible : ∀ C, pencil.ok (point C)
  exact_on : ∀ D C, 2 * (cost D).atPt (point C) = (C.twiceCost D : ℝ)
  guarantee : ∀ D p, pencil.ok p →
    ∃ C : Circuit (Fin N), (C.twiceCost D : ℝ) ≤ 2*α*(cost D).atPt p

lemma TourSDP.bound (P : TourSDP N E R α) (ha : 1 ≤ α) (ha' : α ≤ 10034/10000)
    (n : ℕ) (D : Pricing (Fin N))
    (h : ∀ C : Circuit (Fin N), 2*10034*(10000*N+3000*n) ≤
          10000*10000*C.twiceCost D) (p : E) (hp : P.pencil.ok p) :
    (N:ℝ) + 3000*n/10000 ≤ (P.cost D).atPt p := by
  obtain ⟨C,hC⟩ := P.guarantee D p hp
  have hn : (0:ℝ) ≤ C.twiceCost D := Nat.cast_nonneg _
  have hpos : 0 ≤ (P.cost D).atPt p :=
    nonneg_of_mul_nonneg_right (hn.trans hC) (by linarith : 0 < 2*α)
  have he : (2:ℝ)*10034*(10000*N+3000*n) ≤ 10000*10000*C.twiceCost D := by
    exact_mod_cast h C
  have hu := mul_le_mul_of_nonneg_right ha' hpos
  linarith


theorem single_sdp {I V : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    [Fintype V] [DecidableEq V] [Fintype R] {S : I → Finset V} (b : Cube I)
    {d : ℕ} (hd : 1 ≤ d) (hi : IndependentTo S (2*d)) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1)
    (P : AffineSDP (crossSlack S b η) E R) :
    η * exp (growth η * d) ≤ 108 * (Fintype.card R + 1 : ℝ)^2 := by
  have h : Factors (fun x y => gap η (translate S b x) (evaluate S y)) (Option R) := by
    simp only [cross_gap]
    exact P.factor
  have he := separated (translate_uniform hi b) (evaluate_uniform hi) le_rfl hd hη hη' h
  rwa [Fintype.card_option,Nat.cast_add,Nat.cast_one] at he

theorem finite_common_sdp [Fintype R] (P : TourSDP N E R α) (ha : 1 ≤ α)
    (ha' : α ≤ 10034/10000) (n d : ℕ) (hn : n = (N-2)/81003)
    (hd : 1 ≤ d) (hdn : 10000000000*d ≤ n) :
    exp (growth (1/10000) * d) ≤ 1080000 * (Fintype.card R + 1 : ℝ)^2 := by
  have hN : 81003002 ≤ N := by omega
  obtain ⟨S,ht,hu⟩ := supply (by omega) hdn
  have hmn : 0 < 3000*n := by omega
  let _ : Nonempty (Fin (3000*n)) := ⟨⟨0,hmn⟩⟩
  have hm : (0:ℝ) < 3000*n := by exact_mod_cast hmn
  obtain ⟨b,D,tour,hex,hgap⟩ := all_sizes N hN n hn S ht
  let M := crossSlack S b (1/10000)
  let Q : AffineSDP M E R := {
    pencil := P.pencil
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
      simp only [M,crossSlack,Fintype.card_fin]
    valid := by
      intro x p hp
      rw [Form.shift_value,sub_nonneg]
      push_cast
      rw [le_div_iff₀ hm]
      have hp' := P.bound ha ha' n (D x) (hgap x) p hp
      linarith
  }
  have hb := single_sdp b hd hu (by norm_num : (0:ℝ) < 1/10000) (by norm_num) Q
  linarith

lemma remove_constants_sq {x r : ℝ} (hr : 0 ≤ r)
    (hx : 720000 ≤ x) (h : exp (4*x) ≤ 1080000*(r+1)^2) : exp x ≤ r := by
  apply remove_constants hx
  apply (pow_le_pow_iff_left₀ (Real.exp_pos _).le (by positivity) (by decide : 2 ≠ 0)).mp
  rw [← Real.exp_nat_mul,mul_pow,show ((2:ℕ):ℝ)*(2*x) = 4*x by push_cast; ring]
  exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))

theorem exponential_common_sdp :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R] (α : ℝ),
        1 ≤ α → α ≤ 10034/10000 → TourSDP N E R α → exp (c*N) ≤ Fintype.card R := by
  let g := growth (1/10000)
  have hg : 0 < g := growth_pos (by norm_num) (by norm_num)
  let c := g/8000000000000000
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨M,hM⟩ := exists_nat_gt (720000/c)
  refine ⟨c,hc,max M 10000000000000000,?_⟩
  intro N hN E R _ _ _ α ha ha' P
  let n := (N-2)/81003
  let d := n / 10000000000
  have hN' : M ≤ N := by omega
  have hd : 1 ≤ d := by unfold d n; omega
  have hdn : 10000000000*d ≤ n := by unfold d; omega
  have hb : (N:ℝ) ≤ 2000000000000000*d := by
    exact_mod_cast (show N ≤ 2000000000000000*d by unfold d n; omega)
  apply remove_constants_sq (by positivity)
  · have hm : 720000/c < N := hM.trans_le (by exact_mod_cast hN')
    rw [div_lt_iff₀ hc] at hm
    linarith
  · refine (Real.exp_le_exp.mpr ?_).trans (finite_common_sdp P ha ha' n d rfl hd hdn)
    change 4*(g/8000000000000000*N) ≤ g*d
    linarith [mul_le_mul_of_nonneg_left hb hg.le]

end FixedHost.Rank.PSD
