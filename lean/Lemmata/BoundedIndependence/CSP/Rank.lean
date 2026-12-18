module

public import Lemmata.BoundedIndependence.Stable.Lower
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Violation counts of a fixed system of parity equations, shifted by a constant.
Each column extends to a sum of one-coordinate tests. At its own word the extension
takes the value `-η`. -/
noncomputable section
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open scoped Classical
namespace CSP
variable {I V : Type} [Fintype I] [Fintype V] [DecidableEq I] [DecidableEq V]

/-- The fraction of coordinates in which `z` differs from `y`, minus `η`. -/
def miss (η : ℝ) (y z : Cube I) : ℝ :=
  (Fintype.card I : ℝ)⁻¹ * (univ.filter fun i => z i ≠ y i).card - η

omit [Fintype V] [DecidableEq V] in
lemma budget [Nonempty I] (η : ℝ) (y : Cube I) : Local.Budget 1 1 (miss η y) := by
  let f (i : I) (z : Cube I) : ℝ := if z i = y i then 0 else 1
  have h (i : I) (_ : i ∈ univ) : Local.Budget 1 1 (f i) := by
    apply Local.Budget.one (U := {i}) _ (by simp) zero_le_one
    · intro x z; unfold f; split <;> split <;> norm_num
    · intro x z h
      unfold f
      rw [h i (mem_singleton_self i)]
  have H := (Local.Budget.add univ f (fun _ => 1) h).unit
    (b := η) (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (Fintype.card I)))
  have hp : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have eq : (fun x => (Fintype.card I : ℝ)⁻¹ * (∑ i, f i x) - η) = miss η y := by
    funext x
    have hs : ∑ i, f i x = ((univ.filter fun i => x i ≠ y i).card : ℝ) := by
      rw [card_filter, Nat.cast_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases hx : x i = y i <;> simp [f, hx]
    rw [hs, miss]
  rwa [eq,sum_const,card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hp] at H

omit [Fintype V] [DecidableEq I] [DecidableEq V] in
lemma miss_le_one {η : ℝ} (hη : 0 ≤ η) (y z : Cube I) : miss η y z ≤ 1 := by
  rcases isEmpty_or_nonempty I with hI | hI
  · simp [miss]; linarith
  have hp : (0:ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos
  have hc : ((univ.filter fun i => z i ≠ y i).card : ℝ) ≤ Fintype.card I := by
    exact_mod_cast card_le_univ _
  have hm : (Fintype.card I : ℝ)⁻¹ * (univ.filter fun i => z i ≠ y i).card ≤ 1 := by
    rw [inv_mul_le_iff₀ hp]; linarith
  unfold miss; linarith

/-- The signed test applied to the shifted violation counts of one fixed system.
The right-hand sides `translate S b x` and the solution words `evaluate S y` are both
`2d`-wise uniform when no `2d` equations are dependent. -/
theorem rank [Nonempty I] (S : I → Finset V) (b : Cube I) {d : ℕ}
    (hi : IndependentTo S (2*d)) (hd : 1 ≤ d) {η u δ : ℝ} (hu : 0 < u) (hδ : 0 ≤ δ)
    (hg : u + δ ≤ η) {c : ℝ}
    (get : ∀ r : ℕ, δ*Real.exp (speed u*d) ≤ 54*(r+1:ℝ)^2 → c ≤ r) :
    (⌈c⌉₊ : ℕ∞) ≤ sdpRank (fun x y => miss η (evaluate S y) (translate S b x)) := by
  have hη : 0 ≤ η := by linarith
  have w := Local.witness_of_budget (δ := δ) (φ := translate S b) (ψ := evaluate S)
    (fun y => miss η (evaluate S y)) (fun _ => budget η _) hd hu.le (c := -η)
    (fun x y => miss_le_one hη _ _)
    (expect_le univ_nonempty fun y _ => by simp [miss]) (by push_cast; linarith)
  apply enat_le_of_forall_nat
  intro r hr
  have hp := (sdpRank_bounds _).2.trans (add_le_add_left hr 1)
  rw [← Nat.cast_one (R := ℕ∞),← Nat.cast_add] at hp
  obtain ⟨A,C,hA,hC,hAC⟩ := psdRank_le_iff.mp hp
  refine ENat.natCast_le_natCast.mpr (Nat.ceil_le.mpr (get r ?_))
  have h := w.semidefinite (translate_uniform hi b) (evaluate_uniform hi) le_rfl hu
    (R := Fin (r+1)) ⟨A,C,hA,hC,fun x y => (hAC x y).trans (PSD.pair_trace _ (hC y).isHermitian).symm⟩
  simpa only [Fintype.card_fin,Nat.cast_add,Nat.cast_one] using h

/-- The number of equations `parity (S i) y = b i` that `y` violates. -/
def viol (S : I → Finset V) (b : Cube I) (y : Cube V) : ℕ :=
  (univ.filter fun i => b i ≠ parity (S i) y).card

omit [Fintype V] [DecidableEq I] [DecidableEq V] in
lemma miss_eq (S : I → Finset V) (b : Cube I) (x y : Cube V) (η : ℝ) :
    miss η (evaluate S y) (translate S b x) =
      (Fintype.card I : ℝ)⁻¹ * viol S (translate S b x) y - η := rfl

omit [Fintype V] [DecidableEq I] [DecidableEq V] in
lemma viol_eq_wt (S : I → Finset V) (b : Cube I) (y : Cube V) : viol S b y = wt S b y := by
  rw [viol, Rank.wt, card_filter]
  refine sum_congr rfl fun i _ => ?_
  cases b i <;> cases parity (S i) y <;> rfl

omit [Fintype V] [DecidableEq I] [DecidableEq V] in
lemma viol_translate (S : I → Finset V) (b : Cube I) (x y : Cube V) :
    viol S (translate S b x) y = viol S b (fun v => x v ^^ y v) := by
  unfold viol
  congr 1
  refine filter_congr fun i _ => ?_
  simp only [Rank.translate, evaluate, sum_xor]
  generalize b i = p; generalize parity (S i) x = q; generalize parity (S i) y = r
  revert p q r; decide

omit [Fintype V] [DecidableEq I] [DecidableEq V] in
/-- On a translate of a far word, every assignment violates at least `e` equations. -/
lemma far_viol {S : I → Finset V} {b : Cube I} {e : ℕ} (h : Distance S b e) (x y : Cube V) :
    e ≤ viol S (translate S b x) y := by
  rw [viol_translate, viol_eq_wt]
  exact h.1 _

/-- Satisfied equations, as a real number. -/
def sat (S : I → Finset V) (b : Cube I) (y : Cube V) : ℝ :=
  (univ.filter fun i => b i = parity (S i) y).card

omit [Fintype V] [DecidableEq I] [DecidableEq V] in
lemma sat_add_viol (S : I → Finset V) (b : Cube I) (y : Cube V) :
    sat S b y + viol S b y = Fintype.card I := by
  rw [sat, viol]
  exact_mod_cast card_filter_add_card_filter_not _

omit [Fintype V] [DecidableEq V] in
/-- Passing from a problem slack to the shifted violation counts. The new matrix is a positive
multiple of rows and columns of the old one, plus a nonnegative constant in each row. -/
lemma reduce {X' Y' : Type} (M : Matrix X' Y' ℝ) (rows : Cube V → X') (cols : Cube V → Y')
    (g : Cube V → Cube V → ℝ) {s : ℝ} (hs : 0 < s) (t : Cube V → ℝ) (ht : ∀ x, 0 ≤ t x)
    (he : ∀ x y, g x y = s⁻¹ * M (rows x) (cols y) + t x) :
    sdpRank (fun x y => g x y : Matrix (Cube V) (Cube V) ℝ) ≤ sdpRank M := by
  have hg : (fun x y => g x y : Matrix (Cube V) (Cube V) ℝ) =
      fun x y => (fun _ => s⁻¹) x * (M.submatrix rows cols) x y + t x := by
    funext x y; rw [he]; rfl
  rw [hg]
  exact (Proof.sdpRank_shift_le _ t ht).trans ((Proof.sdpRank_scaleRows_le _ (fun _ => s⁻¹)
    (fun _ => by positivity)).trans (Proof.sdpRank_submatrix_le _ _ _))

end CSP
