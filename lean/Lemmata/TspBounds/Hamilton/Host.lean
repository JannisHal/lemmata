module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Homogeneous
public import Lemmata.BoundedIndependence.FixedHost.PSD.Rank
public import Lemmata.BoundedIndependence.FixedHost.Rank.LP

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-!
A hard subfamily sharing a single host. The repair chosen for a column
is allowed to depend on that column. The signed test extracts one class
working simultaneously against arbitrary linear and real SDP factorizations.
-/

noncomputable section
namespace Hamilton
open FixedHost FixedHost.Rank FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

variable {X Y I J R : Type} [Fintype R]
variable (M : X → Y → ℝ) (host : Y → J)

/-- Columns sharing the same repair, hence one fixed host. -/
def piece (j : J) (x : X) (y : {y // host y = j}) := M x y.val

def extendZero [DecidableEq J] (j : J) (x : X) (y : Y) :=
  if host y = j then M x y else 0

def asPSD (F : NNFactors M R) : Factors M R := by
  classical
  refine ⟨fun x => diagonal (fun i => F.left i x), fun y => diagonal (fun i => F.right i y),
    fun x => posSemidef_diagonal_iff.mpr (fun i => F.left_nn i x),
    fun y => posSemidef_diagonal_iff.mpr (fun i => F.right_nn i y),?_⟩
  intro x y
  rw [F.value]
  simp [pair,diagonal_apply]

def pad [DecidableEq J] (j : J) (F : Factors (piece M host j) R) :
    Factors (extendZero M host j) R := by
  refine ⟨F.left,fun y => if eq : host y = j then F.right ⟨y,eq⟩ else 0,
    F.left_pos,?_,?_⟩
  · intro y
    split
    · exact F.right_pos _
    · exact PosSemidef.zero
  · intro x y
    by_cases h : host y = j
    · simpa [piece,extendZero,h] using F.value x ⟨y,h⟩
    · simp [pair,extendZero,h]

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable [Fintype I] [DecidableEq I] [Nonempty I]
variable [Fintype J] [DecidableEq J] [Nonempty J]
variable {φ : X → Cube I} {ψ : Y → Cube I} {d t : ℕ} {η : ℝ}

def distance (φ : X → Cube I) (ψ : Y → Cube I) (η : ℝ) :=
  fun x y => gap η (φ x) (ψ y)

def Hard (A : X → Y → ℝ) (b : ℝ) :=
  ∀ (T : Type) [Fintype T], Factors A T → b ≤ 108 * (Fintype.card T:ℝ)^2

/-- One repair class carries at least the average signed obstruction. -/
theorem one_host (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (hd : 2*d ≤ t)
    (hd' : 1 ≤ d) (hp : 0 < η) (hb : η ≤ 1) :
    ∃ j, Hard (piece (distance φ ψ η) host j)
      (η * exp (growth η * d) / (Fintype.card J : ℝ)) := by
  let k := (Fintype.card J : ℝ)
  have hk : 0 < k := by unfold k; positivity
  let f := extendZero (distance φ ψ η) host
  let test := signed φ ψ d (rho (duration η))
  have hs : ∑ j : J, test (f j) ≤ ∑ _j : J, -η/2/k := by
    have split (x : X) (y : Y) : ∑ j, f j x y = gap η (φ x) (ψ y) := by
      simp [f,extendZero,distance]
    unfold test
    rw [← signed_sum]
    simp only [split,signed_gap _ hφ hψ hd hd' η,rho_duration hb,
      sum_const,card_univ,nsmul_eq_mul]
    change 1/2-η-(1-η/2)^2/2 ≤ k*(-η/2/k)
    rw [mul_div_cancel₀ _ hk.ne']
    linarith [sq_nonneg η]
  obtain ⟨j,_,hj⟩ := exists_le_of_sum_le univ_nonempty hs
  refine ⟨j,?_⟩
  intro T _ F
  have up : ∀ x y, f j x y ≤ 1 := by
    intro x y
    unfold f extendZero
    split
    · exact gap_le_one _ _ hp.le
    · exact zero_le_one
  have he := (factor_test hφ hψ hd (duration_pos hp hb) (pad _ host j F) up).trans hj
  let r := (Fintype.card T:ℝ)
  have bound : η/k ≤ 108 * exp (-(growth η*d)) * r^2 := by
    unfold growth r
    rw [div_right_comm,neg_div] at he
    linarith
  have fin := mul_le_mul_of_nonneg_right bound (Real.exp_pos (growth η*d)).le
  rw [div_mul_eq_mul_div] at fin
  refine fin.trans (le_of_eq ?_)
  change 108 * exp (-(growth η*d)) * r^2 * exp (growth η*d) = 108*r^2
  rw [mul_right_comm _ (r^2),mul_assoc 108,←Real.exp_add,neg_add_cancel,Real.exp_zero,mul_one]

end Hamilton
