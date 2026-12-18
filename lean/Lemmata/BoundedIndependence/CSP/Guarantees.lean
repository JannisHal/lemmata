module

public import Lemmata.BoundedIndependence.CSP.Bounds
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Max-3-XOR and Max-3-SAT on one fixed system with completeness and soundness guarantees
`(c,s)`, as in Theorem 1.3(i) and (ii) of the main paper: on every instance of which at most a
fraction `s` of the constraints can be satisfied, a formulation must certify that at most a
fraction `c` can. The factor versions are `CSP.xor_bounds` and `CSP.sat_bounds`. -/
noncomputable section
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open scoped Classical
namespace CSP

/-- **Theorem 1.3(i) with guarantees.** Max-3-XOR on one fixed system, the right-hand sides
varying, with guarantees `C = c m` and `S = s m` for `1/2 < s` and `c < 1`; the paper
states the case `s ≤ c`. -/
theorem xor_guarantees {s c : ℝ} (hs : 1/2 < s) (hc : c < 1) :
    ∃ (L : ℕ) (κ : ℝ), 0 < L ∧ 0 < κ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ S : Fin (L*n) → Finset (Fin (3*n)), System L n S ∧
        (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤
          fcSDP 1 (sat S) (fun _ => c * ((L*n : ℕ) : ℝ)) (fun _ => s * ((L*n : ℕ) : ℝ)) ∧
        (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤
          fcLP 1 (sat S) (fun _ => c * ((L*n : ℕ) : ℝ)) (fun _ => s * ((L*n : ℕ) : ℝ)) := by
  have hδ : 1 - s < 1/2 := by linarith
  have hη : 0 < 1 - c := by linarith
  obtain ⟨L, κ, hL, hκ, N₀, h⟩ := engine hδ hη
  refine ⟨L, κ, hL, hκ, N₀, fun n hn => ?_⟩
  obtain ⟨S, D, hS, hpos, hfar, hdist, hrank⟩ := h n hn
  refine ⟨S, hS, ?_⟩
  set m : ℝ := ((L*n : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast hpos
  have sound : ∀ x, IsSoundInstance 1 (sat S) (fun _ => s * m) (translate S (word D) x) := by
    intro x y
    have := sat_far hdist x y
    simp only [one_mul]
    nlinarith
  let M := problemSlack 1 (sat S) (fun _ => c * m) (fun _ => s * m)
  have key : sdpRank (fun x y => miss (1 - c) (evaluate S y) (translate S (word D) x))
      ≤ sdpRank M := by
    refine reduce M (fun x => ⟨translate S (word D) x, sound x⟩) id _ (s := m) hm0
      (fun _ => 0) (fun _ => le_rfl) ?_
    intro x y
    rw [miss_far]
    simp only [M, problemSlack, one_mul, id]
    rw [sat_eq]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [Proof.fcSDP_eq one_ne_zero]; exact hrank.trans key
  · rw [Proof.fcLP_eq one_ne_zero]; exact (hrank.trans key).trans (Proof.sdpRank_le_lpRank M)

/-- **Theorem 1.3(ii) with guarantees.** Max-3-SAT with zero-one weights on the `8m` clauses of
the scopes of one fixed system, with guarantees `C(W) = c |W|` and `S(W) = s |W|` for
`7/8 < s` and `c < 1`; the paper states the case `s ≤ c`. -/
theorem sat_guarantees {s c : ℝ} (hs : 7/8 < s) (hc : c < 1) :
    ∃ (L : ℕ) (κ : ℝ), 0 < L ∧ 0 < κ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      ∃ S : Fin (L*n) → Finset (Fin (3*n)), System L n S ∧
        Fintype.card (Pattern S) = 8*(L*n) ∧
        (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤
          fcSDP 1 (clauses S) (fun W => c * W.card) (fun W => s * W.card) ∧
        (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤
          fcLP 1 (clauses S) (fun W => c * W.card) (fun W => s * W.card) := by
  have hδ : 4*(1 - s) < 1/2 := by linarith
  have hη : 0 < 4*(1 - c) := by linarith
  obtain ⟨L, κ, hL, hκ, N₀, h⟩ := engine hδ hη
  refine ⟨L, κ, hL, hκ, N₀, fun n hn => ?_⟩
  obtain ⟨S, D, hS, hpos, hfar, hdist, hrank⟩ := h n hn
  have hcard : ∀ b, (reject S b).card = 4*(L*n) := fun b => by
    rw [card_reject hS.triple, Fintype.card_fin]
  refine ⟨S, hS, by rw [card_patterns hS.triple, Fintype.card_fin], ?_⟩
  set m : ℝ := ((L*n : ℕ) : ℝ) with hm
  have hm0 : 0 < m := by rw [hm]; exact_mod_cast hpos
  have hW : ∀ x, ((reject S (translate S (word D) x)).card : ℝ) = 4*m := fun x => by
    rw [hcard, hm]; push_cast; ring
  have hval : ∀ x y, clauses S (reject S (translate S (word D) x)) y =
      4*m - viol S (translate S (word D) x) y := fun x y => by
    rw [clauses_reject, hcard, hm]; push_cast; ring
  have sound : ∀ x, IsSoundInstance 1 (clauses S) (fun W => s * W.card)
      (reject S (translate S (word D) x)) := by
    intro x y
    have : (D.card : ℝ) ≤ viol S (translate S (word D) x) y := by
      exact_mod_cast far_viol hdist x y
    simp only [one_mul]
    rw [hval, hW]
    nlinarith
  let M := problemSlack 1 (clauses S) (fun W => c * W.card) (fun W => s * W.card)
  have key : sdpRank (fun x y => miss (4*(1 - c)) (evaluate S y) (translate S (word D) x))
      ≤ sdpRank M := by
    refine reduce M (fun x => ⟨reject S (translate S (word D) x), sound x⟩) id _ (s := m) hm0
      (fun _ => 0) (fun _ => le_rfl) ?_
    intro x y
    rw [miss_far]
    simp only [M, problemSlack, one_mul, id]
    rw [hval, hW]
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · rw [Proof.fcSDP_eq one_ne_zero]; exact hrank.trans key
  · rw [Proof.fcLP_eq one_ne_zero]; exact (hrank.trans key).trans (Proof.sdpRank_le_lpRank M)

end CSP
