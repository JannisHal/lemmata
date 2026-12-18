module

public import Lemmata.BoundedIndependence.Method.Printed
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Section 3 of the main paper in its printed form: the consequence of the factorization theorem
for reductions (Theorem 3.2), local sums under noise (Lemma 3.3) and the lower bound from chosen
solutions (Theorem 3.4). Formulations with guarantees, their complexities `fcLP` and `fcSDP` and
the factorization theorem are those of the extended-formulation core. -/
noncomputable section
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open scoped BigOperators
open Real (exp log)
namespace Method

section Reduction
variable {Inst Sol X Y : Type}

/-- **Theorem 3.2, consequence for reductions.** Rows of sound instances, chosen solutions as
columns, nonnegative row factors and nonnegative row shifts. -/
theorem reduction_ranks {τ : ℝ} (hτ : τ ≠ 0) (val : Inst → Sol → ℝ) (Cg Sd : Inst → ℝ)
    (f : X → Inst) (hf : ∀ x, IsSoundInstance τ val Sd (f x)) (w : Y → Sol)
    (ρ σ : X → ℝ) (hρ : ∀ x, 0 ≤ ρ x) (hσ : ∀ x, 0 ≤ σ x) (N : X → Y → ℝ)
    (hN : ∀ x y, N x y = ρ x * (τ * (Cg (f x) - val (f x) (w y))) + σ x) :
    nonnegRank (N : Matrix X Y ℝ) ≤ fcLP τ val Cg Sd + 1 ∧
      psdRank (N : Matrix X Y ℝ) ≤ fcSDP τ val Cg Sd + 1 := by
  let Sl := problemSlack τ val Cg Sd
  have he : (N : Matrix X Y ℝ) = fun x y =>
      ρ x * (Sl.submatrix (fun x => (⟨f x, hf x⟩ : {g : Inst // IsSoundInstance τ val Sd g})) w)
        x y + σ x := by
    funext x y; rw [hN]; rfl
  refine ⟨?_, ?_⟩
  · refine (Proof.nonnegRank_le_lpRank_add_one _).trans (add_le_add ?_ le_rfl)
    rw [Proof.fcLP_eq hτ, he]
    exact (Proof.lpRank_shift_le _ σ hσ).trans
      ((Proof.lpRank_scaleRows_le _ ρ hρ).trans (Proof.lpRank_submatrix_le _ _ _))
  · refine (Proof.psdRank_le_sdpRank_add_one _).trans (add_le_add ?_ le_rfl)
    rw [Proof.fcSDP_eq hτ, he]
    exact (Proof.sdpRank_shift_le _ σ hσ).trans
      ((Proof.sdpRank_scaleRows_le _ ρ hρ).trans (Proof.sdpRank_submatrix_le _ _ _))
end Reduction

section Local
variable {I J : Type} [DecidableEq I] [Fintype I] [Fintype J]

/-- The noise budget of a constant plus a sum of terms that read few coordinates. -/
lemma budget_of_terms (b : ℝ) (h : J → Rank.Field I) (U : J → Finset I) (k : ℕ)
    (osc : J → ℝ) (hr : ∀ j, Local.Reads (U j) (h j)) (hk : ∀ j, (U j).card ≤ k)
    (ho : ∀ j x z, h j z ≤ h j x + osc j) :
    Local.Budget k (∑ j, osc j) (fun z => b + ∑ j, h j z) := by
  have hpos : ∀ j, 0 ≤ osc j := fun j => by
    have := ho j (fun _ => true) (fun _ => true); linarith
  have hs := Local.Budget.add univ h osc fun j _ => Local.Budget.one (hr j) (hk j) (hpos j) (ho j)
  have hu := hs.unit (a := 1) (b := -b) zero_le_one
  have e : (fun x => 1 * (∑ j ∈ univ, h j x) - -b) = fun z => b + ∑ j, h j z := by
    funext z; ring
  rw [e, one_mul] at hu
  exact hu

/-- **Lemma 3.3 (local sums under noise), printed form.** For `s = e^{-u}` the noise `T_{s^2}`
is `noise (rho u ^ 2)`. -/
theorem local_noise (b : ℝ) (h : J → Rank.Field I) (U : J → Finset I) (k : ℕ)
    (osc : J → ℝ) (hr : ∀ j, Local.Reads (U j) (h j)) (hk : ∀ j, (U j).card ≤ k)
    (ho : ∀ j x z, h j z ≤ h j x + osc j) :
    Local.Degree k (fun z => b + ∑ j, h j z) ∧
      ∀ u : ℝ, 0 ≤ u → ∀ z, noise (rho u ^ 2) (fun z => b + ∑ j, h j z) z ≤
        (b + ∑ j, h j z) + k * u * ∑ j, osc j := by
  have hb := budget_of_terms b h U k osc hr hk ho
  refine ⟨hb.degree, fun u hu z => ?_⟩
  have := hb.drift u hu z
  linarith
end Local

/-- `1 - e^{-u} ≥ u/2` for `0 ≤ u ≤ 1`. -/
lemma one_sub_rho_ge {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) : u/2 ≤ 1 - rho u := by
  have h1 : u + 1 ≤ exp u := Real.add_one_le_exp u
  have h2 : rho u * exp u = 1 := by rw [rho, ← Real.exp_add]; simp
  have h3 : 0 < rho u := rho_pos u
  nlinarith

/-- **Theorem 3.4 (lower bound from chosen solutions), printed form.** The chosen solutions
`w y`, the sound instances `f x` and nonnegative row factors and shifts turn the slack into a
constant plus a sum of terms `h y j`, each reading at most `k` coordinates, with oscillations
summing to at most one. -/
theorem chosen_solutions :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {Inst Sol I X Y J : Type} [DecidableEq I] [Fintype I] [Fintype X] [Fintype Y]
        [Nonempty X] [Nonempty Y] [Fintype J] (τ : ℝ), τ ≠ 0 →
        ∀ (val : Inst → Sol → ℝ) (Cg Sd : Inst → ℝ) (φ : X → Cube I) (ψ : Y → Cube I) (d k : ℕ),
        UniformTo φ (2*d) → UniformTo ψ (2*d) → 1 ≤ k → k ≤ d →
        ∀ (f : X → Inst) (w : Y → Sol) (ρ σ : X → ℝ) (b : Y → ℝ) (h : Y → J → Rank.Field I)
          (U : Y → J → Finset I) (osc : Y → J → ℝ) (δ : ℝ),
        (∀ x, IsSoundInstance τ val Sd (f x)) → (∀ x, 0 ≤ ρ x) → (∀ x, 0 ≤ σ x) →
        (∀ y j, Local.Reads (U y j) (h y j)) → (∀ y j, (U y j).card ≤ k) →
        (∀ y j x z, h y j z ≤ h y j x + osc y j) → (∀ y, ∑ j, osc y j ≤ 1) →
        (∀ x y, ρ x * (τ * (Cg (f x) - val (f x) (w y))) + σ x = b y + ∑ j, h y j (φ x)) →
        (∀ x y, b y + ∑ j, h y j (φ x) ≤ 1) →
        0 < δ → δ ≤ 1 → (𝔼 y, (b y + ∑ j, h y j (ψ y))) ≤ -δ →
          (∀ r : ℕ, fcLP τ val Cg Sd ≤ r → δ * exp (c * d * (δ/k)^(3/2:ℝ)) ≤ C * (r + 1)) ∧
          (∀ r : ℕ, fcSDP τ val Cg Sd ≤ r →
            δ * exp (c * d * (δ/k)^(3/2:ℝ)) ≤ C * (r + 1)^2) := by
  refine ⟨κ0 * (1/4:ℝ)^(3/2:ℝ), 108, by have := κ0_pos; positivity, by norm_num, ?_⟩
  intro Inst Sol I X Y J _ _ _ _ _ _ _ τ hτ val Cg Sd φ ψ d k hφ hψ hk1 hkd f w ρ σ b h U osc δ
    hf hρ hσ hr hU ho hsum he h1 hδ hδ1 hneg
  -- the column functions and their noise budget
  let F : Y → Rank.Field I := fun y z => b y + ∑ j, h y j z
  have hb : ∀ y, Local.Budget k 1 (F y) := fun y =>
    (budget_of_terms (b y) (h y) (U y) k (osc y) (hr y) (hU y) (ho y)).mono (hsum y) le_rfl
      (by have := fun j => (by have := ho y j (fun _ => true) (fun _ => true); linarith :
            0 ≤ osc y j); exact sum_nonneg fun j _ => this j)
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk1
  set u : ℝ := δ/(2*k) with hu_def
  have hu0 : 0 < u := by positivity
  have hu1 : u ≤ 1 := by
    rw [hu_def, div_le_one (by positivity)]
    have : (1:ℝ) ≤ k := by exact_mod_cast hk1
    linarith
  have W : Local.Witness φ ψ (fun x y => F y (φ x)) d u (δ/2) := by
    refine Local.witness_of_budget F hb hkd hu0.le (fun x y => h1 x y) hneg ?_
    rw [hu_def]; field_simp; ring_nf; linarith
  -- ranks of the matrix of values at the chosen solutions
  obtain ⟨hlp, hsdp⟩ := reduction_ranks hτ val Cg Sd f hf w ρ σ hρ hσ
    (fun x y => F y (φ x)) (fun x y => (he x y).symm)
  -- the exponent
  have hrate : κ0 * (1/4:ℝ)^(3/2:ℝ) * (δ/k)^(3/2:ℝ) ≤ speed u := by
    have h2 : u/2 ≤ 1 - rho u := one_sub_rho_ge hu0.le hu1
    have h3 : (1/4:ℝ) * (δ/k) = u/2 := by rw [hu_def]; field_simp; ring
    calc κ0 * (1/4:ℝ)^(3/2:ℝ) * (δ/k)^(3/2:ℝ)
        = κ0 * ((1/4:ℝ) * (δ/k))^(3/2:ℝ) := by
          rw [Real.mul_rpow (by norm_num) (by positivity)]; ring
      _ = κ0 * (u/2)^(3/2:ℝ) := by rw [h3]
      _ ≤ κ0 * (1 - rho u)^(3/2:ℝ) := by
          gcongr
          · exact κ0_pos.le
      _ ≤ speed u := speed_ge hu0
  have hab : κ0 * (1/4:ℝ)^(3/2:ℝ) * d * (δ/k)^(3/2:ℝ) =
      (κ0 * (1/4:ℝ)^(3/2:ℝ) * (δ/k)^(3/2:ℝ)) * d := by ring
  refine ⟨fun r hr' => ?_, fun r hr' => ?_⟩
  · have hN : nonnegRank (fun x y => F y (φ x) : Matrix X Y ℝ) ≤ ((r+1 : ℕ) : ℕ∞) := by
      refine hlp.trans ?_; push_cast; exact add_le_add hr' le_rfl
    obtain ⟨G⟩ := nnFactors_of_rank hN
    have hW := W.nonnegative hφ hψ le_rfl hu0 G
    rw [Fintype.card_fin] at hW
    push_cast at hW
    rw [hab]
    refine exp_compare hrate (Nat.cast_nonneg d) (by positivity) fun _ => ?_
    have : 0 ≤ (r:ℝ) + 1 := by positivity
    nlinarith [Real.exp_pos (speed u * d)]
  · have hN : psdRank (fun x y => F y (φ x) : Matrix X Y ℝ) ≤ ((r+1 : ℕ) : ℕ∞) := by
      refine hsdp.trans ?_; push_cast; exact add_le_add hr' le_rfl
    obtain ⟨G⟩ := psdFactors_of_rank hN
    have hW := W.semidefinite hφ hψ le_rfl hu0 G
    rw [Fintype.card_fin] at hW
    push_cast at hW
    rw [hab]
    refine exp_compare hrate (Nat.cast_nonneg d) (by positivity) fun _ => ?_
    nlinarith [Real.exp_pos (speed u * d)]

end Method
