module

public import Lemmata.BoundedIndependence.Method.Chosen
public import Lemmata.ExtendedFormulations.Proof.SDPFarkas
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! **Corollary 4.4 (products of semidefinite cones).** Under the hypotheses of Theorem 4.2
(`Method.chosen_solutions`), every semidefinite formulation whose affine map takes values in
block-diagonal matrices with diagonal blocks of orders `r_1, …, r_t` satisfies
`δ exp(c d (δ/k)^{3/2}) ≤ C (1 + ∑ r_i^2)`.

The factorization is obtained blockwise from the Farkas lemma for spectrahedra of the core
library: the certificate of a valid inequality pairs with a block-diagonal matrix only through
its diagonal blocks, which are again positive semidefinite. The separating functional is then
bounded on each block by the positive semidefinite factor test, and on the row shifts by the
nonnegative one. -/
noncomputable section
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open scoped BigOperators
open Real (exp log)
namespace Method

section Blocks
variable {ι : Type} [Fintype ι] {r : ι → ℕ}

/-- A matrix indexed by `Σ i, Fin (r i)` is block diagonal. -/
def BlockDiag (A : Matrix (Σ i, Fin (r i)) (Σ i, Fin (r i)) ℝ) : Prop :=
  ∀ a b : (Σ i, Fin (r i)), a.1 ≠ b.1 → A a b = 0

/-- The diagonal block `i`. -/
def blk (A : Matrix (Σ i, Fin (r i)) (Σ i, Fin (r i)) ℝ) (i : ι) :
    Matrix (Fin (r i)) (Fin (r i)) ℝ :=
  A.submatrix (fun a => (⟨i, a⟩ : Σ j, Fin (r j))) (fun a => (⟨i, a⟩ : Σ j, Fin (r j)))

lemma trace_blockDiag (T G : Matrix (Σ i, Fin (r i)) (Σ i, Fin (r i)) ℝ) (hG : BlockDiag G) :
    (T * G).trace = ∑ i, (blk T i * blk G i).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, blk, Matrix.submatrix_apply]
  rw [Fintype.sum_sigma]
  refine sum_congr rfl fun i _ => sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_sigma, sum_eq_single_of_mem i (mem_univ i)
    (fun j _ hj => sum_eq_zero fun b _ => by rw [hG ⟨j, b⟩ ⟨i, a⟩ hj, mul_zero])]

omit [Fintype ι] in
lemma blk_posSemidef {A : Matrix (Σ i, Fin (r i)) (Σ i, Fin (r i)) ℝ} (hA : A.PosSemidef)
    (i : ι) : (blk A i).PosSemidef :=
  hA.submatrix (fun a => (⟨i, a⟩ : Σ j, Fin (r j)))

end Blocks

/-- **Corollary 4.4.** -/
theorem block_solutions :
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
        ∀ {ι V : Type} [Fintype ι] [AddCommGroup V] [Module ℝ V] (r : ι → ℕ)
          (L : AffineSubspace ℝ V)
          (G : V →ᵃ[ℝ] Matrix (Σ i, Fin (r i)) (Σ i, Fin (r i)) ℝ)
          (p : Sol → V) (wf : Inst → V →ᵃ[ℝ] ℝ),
          (∀ z ∈ L, BlockDiag (G z)) → IsSDPFormulationOf τ val Cg Sd L G p wf →
          δ * exp (c * d * (δ/k)^(3/2:ℝ)) ≤ C * (1 + ∑ i, (r i : ℝ)^2) := by
  refine ⟨κ0 * (1/4:ℝ)^(3/2:ℝ), 108, by have := κ0_pos; positivity, by norm_num, ?_⟩
  intro Inst Sol I X Y J _ _ _ _ _ _ _ τ hτ val Cg Sd φ ψ d k hφ hψ hk1 hkd f w ρ σ b h U osc δ
    hf hρ hσ hr hU ho hsum he h1 hδ hδ1 hneg ι V _ _ _ r L G p wf hblock hform
  -- the column functions and their noise budget, as in `chosen_solutions`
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
  -- the blockwise certificates
  obtain ⟨hpts, hvalid⟩ := hform
  have hne : ∃ z ∈ L, (G z).PosSemidef := by
    obtain ⟨y₀⟩ := (inferInstance : Nonempty Y)
    exact ⟨p (w y₀), (hpts (w y₀)).1, (hpts (w y₀)).2⟩
  have hcert : ∀ x, ∃ (T : Matrix (Σ i, Fin (r i)) (Σ i, Fin (r i)) ℝ) (t₀ : ℝ),
      T.PosSemidef ∧ 0 ≤ t₀ ∧ ∀ y, τ * (Cg (f x) - val (f x) (w y)) =
        ∑ i, (blk T i * blk (G (p (w y))) i).trace + t₀ := by
    intro x
    obtain ⟨hval, hle⟩ := hvalid (f x) (hf x)
    let g : V →ᵃ[ℝ] ℝ := AffineMap.const ℝ V (τ * Cg (f x)) - τ • wf (f x)
    have hg : ∀ z, g z = τ * Cg (f x) - τ * wf (f x) z := fun z => by
      simp [g]
    obtain ⟨T, t₀, hT, ht₀, hrep⟩ := Proof.sdp_farkas L G g hne (fun z hz hzp => by
      rw [hg]; have := hle z ⟨hz, hzp⟩; linarith)
    refine ⟨T, t₀, hT, ht₀, fun y => ?_⟩
    have hy := hrep (p (w y)) (hpts (w y)).1 (hpts (w y)).2
    rw [hg, hval (w y), trace_blockDiag T _ (hblock _ (hpts (w y)).1)] at hy
    rw [mul_sub, ← hy]
  choose T t₀ hT ht₀ hrep using hcert
  -- the matrix of values at the chosen solutions, split into blocks and a row shift
  let Mb : ι → X → Y → ℝ := fun i x y =>
    PSD.pair (ρ x • blk (T x) i) (blk (G (p (w y))) i)
  let Ms : X → Y → ℝ := fun x _ => ρ x * t₀ x + σ x
  have hpair : ∀ i x y, Mb i x y = ρ x * (blk (T x) i * blk (G (p (w y))) i).trace := by
    intro i x y
    simp only [Mb]
    rw [PSD.pair_smul, PSD.pair_trace _ (blk_posSemidef (hpts (w y)).2 i).isHermitian]
  have hsplit : ∀ x y, F y (φ x) = ∑ i, Mb i x y + Ms x y := by
    intro x y
    simp only [F, ← he x y, hrep x y, Ms]
    simp only [hpair, mul_add, mul_sum]
    ring
  have hMb_nn : ∀ i x y, 0 ≤ Mb i x y := fun i x y =>
    PSD.pair_nn ((blk_posSemidef (hT x) i).smul (hρ x)) (blk_posSemidef (hpts (w y)).2 i)
  have hMs_nn : ∀ x y, 0 ≤ Ms x y := fun x _ =>
    add_nonneg (mul_nonneg (hρ x) (ht₀ x)) (hσ x)
  have htot : ∀ x y, ∑ i, Mb i x y + Ms x y ≤ 1 := fun x y => by
    rw [← hsplit]; exact h1 x y
  have hMb_le : ∀ i x y, Mb i x y ≤ 1 := fun i x y => by
    have := single_le_sum (fun j _ => hMb_nn j x y) (mem_univ i)
    linarith [htot x y, hMs_nn x y]
  have hMs_le : ∀ x y, Ms x y ≤ 1 := fun x y => by
    have := sum_nonneg fun j (_ : j ∈ univ) => hMb_nn j x y
    linarith [htot x y]
  -- factors of the pieces
  let Fb : ∀ i, PSD.Factors (Mb i) (Fin (r i)) := fun i =>
    ⟨fun x => ρ x • blk (T x) i, fun y => blk (G (p (w y))) i,
      fun x => (blk_posSemidef (hT x) i).smul (hρ x), fun y => blk_posSemidef (hpts (w y)).2 i,
      fun _ _ => rfl⟩
  let Fs : NNFactors Ms Unit :=
    ⟨fun _ x => ρ x * t₀ x + σ x, fun _ _ => 1,
      fun _ x => add_nonneg (mul_nonneg (hρ x) (ht₀ x)) (hσ x), fun _ _ => zero_le_one,
      fun x y => by simp [Ms]⟩
  -- the separating functional on the pieces
  have hdet := W.detects hφ le_rfl
  have hsum_signed : signed φ ψ d (rho u) (fun x y => F y (φ x)) =
      ∑ i, signed φ ψ d (rho u) (Mb i) + signed φ ψ d (rho u) Ms := by
    have e1 : (fun x y => F y (φ x)) = fun x y => 1 * (∑ i, Mb i x y) - (-1) * Ms x y := by
      funext x y; rw [hsplit]; ring
    rw [e1, signed_diff, signed_sum]; ring
  have hlow_b : ∀ i, -(54 * exp (-(speed u*d)) * (r i : ℝ)^2) ≤ signed φ ψ d (rho u) (Mb i) := by
    intro i
    have := PSD.factor_test hφ hψ le_rfl hu0 (Fb i) (hMb_le i)
    simpa [Fintype.card_fin] using this
  have hlow_s : -(2 * (9 * exp (-(speed u*d)))) * (1 : ℝ) ≤ signed φ ψ d (rho u) Ms := by
    have := Fs.test hMs_le hφ hψ le_rfl (rho_pos u).le (rho_le hu0.le) (by positivity)
      (positive_approx hu0 d)
    simpa using this
  have hE : 0 < exp (speed u * d) := Real.exp_pos _
  have hbound : δ * exp (speed u * d) ≤ 108 * (1 + ∑ i, (r i : ℝ)^2) := by
    have hsumb : -(54 * exp (-(speed u*d)) * ∑ i, (r i : ℝ)^2) ≤ ∑ i, signed φ ψ d (rho u) (Mb i) := by
      rw [mul_sum, ← sum_neg_distrib]; exact sum_le_sum fun i _ => hlow_b i
    have hk : δ/2 ≤ (54 * ∑ i, (r i : ℝ)^2 + 18) * exp (-(speed u*d)) := by
      have := hsum_signed ▸ hdet; nlinarith
    have hmul := mul_le_mul_of_nonneg_right hk hE.le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul
    have hs : 0 ≤ ∑ i, (r i : ℝ)^2 := sum_nonneg fun i _ => sq_nonneg _
    nlinarith
  -- the exponent, as in `chosen_solutions`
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
  rw [hab]
  exact exp_compare hrate (Nat.cast_nonneg d)
    (by have := sum_nonneg fun i (_ : i ∈ univ) => sq_nonneg (r i : ℝ); positivity)
    fun _ => hbound

end Method
