module

public import Lemmata.BoundedIndependence.Method.Chosen
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! **Lemma C.3 (chosen tours)** in full generality: metrics given by strings, chosen cyclic orders
whose leg costs lie in `[0, M₀]` and each depend on at most `k` coordinates of the string on all
strings, sound row metrics and cheap chosen orders on their own strings. It is the TSP instance of
Theorem 4.2 (`Method.chosen_solutions`), with the problem restricted to the row metrics, as in the
last sentence of the lemma. -/
noncomputable section
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open scoped BigOperators
open Real (exp log)
namespace Method

/-- Cyclic orders of the cities `Fin N`, as successor permutations with a single cycle through all
cities. -/
def CyclicOrder (N : ℕ) := {T : Equiv.Perm (Fin N) // T.IsCycle ∧ T.support = univ}

/-- The cost of a cyclic order: the sum of its `N` leg costs. -/
def tourCost {N : ℕ} (D : Fin N → Fin N → ℝ) (T : CyclicOrder N) : ℝ := ∑ i, D i (T.1 i)

/-- **Lemma C.3.** With `δ = (β - γ)/M₀`, every linear formulation of size `r`, and every
semidefinite formulation of size `r`, of the minimum cost of a cyclic order on the row metrics
with the guarantees `C = βN` and `S = αβN` satisfies the stated bound. -/
theorem chosen_tours :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {I X Y : Type} [DecidableEq I] [Fintype I] [Fintype X] [Fintype Y] [Nonempty X]
        [Nonempty Y] {N : ℕ} (Dm : Cube I → Fin N → Fin N → ℝ) (φ : X → Cube I) (ψ : Y → Cube I)
        (d k : ℕ), UniformTo φ (2*d) → UniformTo ψ (2*d) → 1 ≤ k → k ≤ d →
        ∀ (T : Y → CyclicOrder N) (U : Y → Fin N → Finset I) (M₀ α β γ : ℝ),
        0 < N → 0 < M₀ → 0 ≤ γ → γ < β → β - γ ≤ M₀ →
        (∀ x (T' : CyclicOrder N), α * β * N ≤ tourCost (Dm (φ x)) T') →
        (∀ y, tourCost (Dm (ψ y)) (T y) ≤ γ * N) →
        (∀ y i, Local.Reads (U y i) (fun z => Dm z i ((T y).1 i))) → (∀ y i, (U y i).card ≤ k) →
        (∀ y i z, 0 ≤ Dm z i ((T y).1 i) ∧ Dm z i ((T y).1 i) ≤ M₀) →
          (∀ r : ℕ, fcLP (-1) (fun x T' => tourCost (Dm (φ x)) T') (fun _ => β * N)
              (fun _ => α * β * N) ≤ r →
            (β - γ)/M₀ * exp (c * d * ((β - γ)/M₀/k)^(3/2:ℝ)) ≤ C * (r + 1)) ∧
          (∀ r : ℕ, fcSDP (-1) (fun x T' => tourCost (Dm (φ x)) T') (fun _ => β * N)
              (fun _ => α * β * N) ≤ r →
            (β - γ)/M₀ * exp (c * d * ((β - γ)/M₀/k)^(3/2:ℝ)) ≤ C * (r + 1)^2) := by
  obtain ⟨c, C, hc, hC, H⟩ := chosen_solutions
  refine ⟨c, C, hc, hC, ?_⟩
  intro I X Y _ _ _ _ _ _ N Dm φ ψ d k hφ hψ hk1 hkd T U M₀ α β γ hN hM hγ hγβ hgap hsound
    hcheap hread hcard hrange
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hβ : 0 ≤ β := by linarith
  -- the normalized leg costs
  let h : Y → Fin N → Rank.Field I := fun y i z => Dm z i ((T y).1 i) / (M₀ * N)
  have hcost : ∀ y z, tourCost (Dm z) (T y) / (M₀ * N) = ∑ i, h y i z := by
    intro y z; simp only [tourCost, h, sum_div]
  refine H (Inst := X) (Sol := CyclicOrder N) (J := Fin N) (-1) (by norm_num)
    (fun x T' => tourCost (Dm (φ x)) T') (fun _ => β * N) (fun _ => α * β * N) φ ψ d k hφ hψ hk1 hkd
    id T (fun _ => 1/(M₀ * N)) (fun _ => 0) (fun _ => -(β/M₀)) h U (fun _ _ => 1/N) ((β - γ)/M₀)
    ?_ ?_ ?_ ?_ hcard ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x T'; have := hsound x T'; simp only [id]; linarith
  · intro x; positivity
  · intro x; exact le_rfl
  · intro y i z z' hz
    simp only [h]
    exact congrArg (· / (M₀ * N)) (hread y i z z' hz)
  · intro y i x z
    simp only [h]
    obtain ⟨h0, -⟩ := hrange y i x
    obtain ⟨-, h1⟩ := hrange y i z
    have e1 : Dm z i ((T y).1 i) / (M₀ * N) ≤ 1 / N := by
      rw [div_le_div_iff₀ (by positivity) hNr]; nlinarith
    have e2 : 0 ≤ Dm x i ((T y).1 i) / (M₀ * N) := by positivity
    linarith
  · intro y; simp [sum_const, card_univ, Fintype.card_fin, hNr.ne']
  · intro x y
    simp only [id]
    rw [← hcost]
    field_simp
    ring
  · intro x y
    rw [← hcost]
    have hle : tourCost (Dm (φ x)) (T y) ≤ M₀ * N := by
      unfold tourCost
      calc ∑ i, Dm (φ x) i ((T y).1 i) ≤ ∑ _i : Fin N, M₀ := sum_le_sum fun i _ => (hrange y i _).2
        _ = M₀ * N := by simp [mul_comm]
    have : tourCost (Dm (φ x)) (T y) / (M₀ * N) ≤ 1 := by
      rw [div_le_one (by positivity)]; exact hle
    have : 0 ≤ β / M₀ := by positivity
    linarith
  · exact div_pos (by linarith) hM
  · rw [div_le_one hM]; exact hgap
  · have hy : ∀ y, -(β/M₀) + ∑ i, h y i (ψ y) ≤ -((β - γ)/M₀) := by
      intro y
      rw [← hcost]
      have h1 : tourCost (Dm (ψ y)) (T y) / (M₀ * N) ≤ γ / M₀ := by
        rw [div_le_div_iff₀ (by positivity) hM]
        nlinarith [hcheap y]
      have : -(β/M₀) + γ/M₀ = -((β - γ)/M₀) := by ring
      linarith
    calc (𝔼 y, (-(β/M₀) + ∑ i, h y i (ψ y))) ≤ 𝔼 _y : Y, -((β - γ)/M₀) :=
          expect_le_expect fun y _ => hy y
      _ = -((β - γ)/M₀) := by simp

end Method
