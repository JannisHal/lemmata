module

public import Lemmata.BoundedIndependence.Method.Printed
public import Lemmata.BoundedIndependence.Method.Chosen
public import Lemmata.BoundedIndependence.Method.Blocks
public import Lemmata.BoundedIndependence.Method.Cones
public import Lemmata.BoundedIndependence.Method.BlockRank
public import Lemmata.BoundedIndependence.Method.Seed
public import Lemmata.BoundedIndependence.Method.Tours
public import Lemmata.BoundedIndependence.HighRate.Main
public import Lemmata.BoundedIndependence.HighRate.Indep
public import Lemmata.BoundedIndependence.HighRate.Strings
public import Lemmata.BoundedIndependence.HighRate.Alphabet
public import Lemmata.BoundedIndependence.HighRate.FactorTwo
public import Lemmata.BoundedIndependence.HighRate.Greedy
public import Lemmata.BoundedIndependence.HighRate.Representability
public import Lemmata.BoundedIndependence.CSP.Bounds
public import Lemmata.BoundedIndependence.CSP.Guarantees
public import Lemmata.BoundedIndependence.CSP.SetCover
public import Lemmata.BoundedIndependence.CSP.Thresholds
public import Lemmata.BoundedIndependence.Stable.Consequences
public import Lemmata.BoundedIndependence.Stable.Knapsack
public import Lemmata.BoundedIndependence.Stable.Subdivision
public import Lemmata.BoundedIndependence.LPPCP
public import Lemmata.BoundedIndependence.Paper.Pullback
public import Lemmata.BoundedIndependence.Paper.Exponent
public import Lemmata.BoundedIndependence.Paper.Tour
public import Lemmata.BoundedIndependence.Paper.Targets
public import Lemmata.BoundedIndependence.Paper.TargetsSDP
public import Lemmata.BoundedIndependence.Paper.TourSDP
public import Lemmata.BoundedIndependence.Paper.Circuit
public import Lemmata.BoundedIndependence.Paper.Split
public import Lemmata.BoundedIndependence.Paper.Separations
public import Lemmata.BoundedIndependence.Paper.FixedList
public import Lemmata.BoundedIndependence.Paper.Mixtures
public import Lemmata.BoundedIndependence.Paper.Amplify
public import Lemmata.BoundedIndependence.Paper.Fractions
public import Lemmata.BoundedIndependence.Paper.Seed
public import Lemmata.BoundedIndependence.Paper.Shrinking
public import Lemmata.BoundedIndependence.Paper.OneMatrix
public import Lemmata.BoundedIndependence.Paper.Layered
public import Lemmata.BoundedIndependence.Paper.Caps
public import Lemmata.BoundedIndependence.Paper.Probabilistic
public import Lemmata.BoundedIndependence.Paper.GeneralMetric
public import Lemmata.BoundedIndependence.Paper.SmallerFactors
public import Lemmata.BoundedIndependence.Paper.PositiveCosts
public import Lemmata.BoundedIndependence.Paper.Grid
public import Lemmata.BoundedIndependence.FixedHost.Paired.Exponential
public import Lemmata.BoundedIndependence.FixedHost.Graphic.Exponential
public import Lemmata.BoundedIndependence.FixedHost.PSD.Linked
public import Lemmata.BoundedIndependence.FixedHost.Rank.Linked

/-!
# Exponential lower bounds via bounded independence, and gap amplification

The entry point of the formalization of the two papers by Nico Pelleriti and Sebastian Pokutta.
The results on the pages are bound to declarations of the modules imported here; the module
`Method` holds the technique, `FixedHost`, `HighRate`, `CSP` and `Stable` the sources and the
applications, and `LPPCP` the companion paper on gap amplification.
-/

@[expose] public section

namespace Lemmata.BoundedIndependence
open FixedHost FixedHost.Rank

-- DOCS_BEGIN_MAIN
/-- **Lemma 5.1.** If the sparse system `S` (equation `i` reads the variables `S i`) is
independent through `t`, then for uniform `y` the string `b + Ay` is `t`-wise uniform for every
fixed `b`; the case `b = 0` is the string `Ay` itself. -/
theorem linear_maps {I V : Type} [DecidableEq V] [Fintype V] {S : I → Finset V} {t : ℕ}
    (ht : IndependentTo S t) (b : Cube I) : UniformTo (translate S b) t :=
  translate_uniform ht b
-- DOCS_END_MAIN

section BaseInstance
open Filter

/-- **Corollary 6.2 (Main Theorem 2): fixed and vanishing fractions.** One sequence of good hosts
(system matrices `S n` with the far rows `D n`) serves both parts and both kinds of formulation:
for `T = D`, certifying any fixed fraction `0 < η ≤ δ` needs linear and semidefinite formulations
of size `exp(f m)` (`Rank.Hard`, `PSD.Hard`), and for every `0 < a < 2/3` and `0 < ρ ≤ 1` there
is `T ⊆ D` of size `⌊m^(1-a)⌋` for which certifying the fraction `ρ |T| / m` needs
`exp(c m^(1-3a/2))`; `Rank.Linked` states this for linear programs and `PSD.Linked` for
semidefinite programs. -/
theorem fixed_and_vanishing {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1/2) :
    ∃ (L : ℕ) (κ : ℝ)
      (S : (n : ℕ) → Fin (L*n) → Finset (Fin (3*n)))
      (D : (n : ℕ) → Finset (Fin (L*n))),
      0 < L ∧ 0 < κ ∧ (∀ᶠ n in atTop, GoodHost L n κ δ (S n) (D n)) ∧
      (∀ η : ℝ, 0 < η → η ≤ δ → ∃ f : ℝ, 0 < f ∧ ∀ᶠ n in atTop,
        Rank.Hard (S n) (word (D n)) η (Real.exp (f * ((L*n:ℕ):ℝ))) ∧
        PSD.Hard (S n) (word (D n)) η (Real.exp (f * ((L*n:ℕ):ℝ)))) ∧
      ∀ a ρ : ℝ, 0 < a → a < 2/3 → 0 < ρ → ρ ≤ 1 →
        ∃ c f c' f' : ℝ, 0 < c ∧ 0 < f ∧ 0 < c' ∧ 0 < f' ∧ ∀ᶠ n in atTop,
          Rank.Linked (S n) (D n) δ ρ a (1-3*a/2) c f ∧
          PSD.Linked (S n) (D n) δ ρ a (1-3*a/2) c' f' := by
  obtain ⟨L, κ, S, D, hL, hκ, hg, h⟩ := Rank.linked_families hδ hδ'
  refine ⟨L, κ, S, D, hL, hκ, hg, fun η hη hηδ => ?_, fun a ρ ha ha' hρ hρ' => ?_⟩
  · have hη1 : η ≤ 1 := by linarith
    have hs := scale_pos hκ
    refine ⟨scale κ * η^(3/2:ℝ) / 16, by positivity, ?_⟩
    filter_upwards [hg] with n g
    refine ⟨fun E R _ _ _ P => le_trans ?_ (Paper.hard_fraction g hη hη1 E R P),
      Paper.hard_fraction_psd g hκ hη hη1⟩
    apply Real.exp_le_exp.mpr
    have hm : (0:ℝ) ≤ ((L*n:ℕ):ℝ) := Nat.cast_nonneg _
    have hp : 0 ≤ scale κ * η^(3/2:ℝ) := by positivity
    nlinarith
  obtain ⟨c, f, hc, hf, hl⟩ := h a ρ ha ha' hρ hρ'
  obtain ⟨c', f', hc', hf', hp⟩ := PSD.linked_at hL hκ hδ hδ' ha ha' hρ hρ'
  refine ⟨c, f, c', f', hc, hf, hc', hf', ?_⟩
  filter_upwards [hl, hp, hg] with n h₁ h₂ h₃
  exact ⟨h₁, h₂ _ _ h₃⟩

end BaseInstance

section Explicit
open Finset OAI.UniqueGamesTheorem.Foundations.PCP ExpanderFamily
open scoped Classical

/-- **Lemma 5.3 (explicit sparse matrices).** For every `k ≥ 1` there are a recipe `R` and
constants `c > 0`, `g ≥ 2` and `D₁` such that for every `i` the matrix `R.array i` (rows indexed
by the ports of the `i`-th expander, columns by two copies of `Vertex i × Fin (3n)`) has `m` rows
and `m / k` columns with `g^i ≤ m ≤ D₁ g^i`, exactly six ones in every row and exactly `6k` ones
in every column, is independent through `2 ⌊c m⌋`, and comes with the partition `R.group i` of
its rows into blocks of `k`. -/
theorem explicit_sparse {k : ℕ} (hk : 0 < k) :
    ∃ (R : Stable.Tanner.Recipe k) (c : ℝ) (g D₁ : ℕ), 0 < c ∧ 2 ≤ g ∧ ∀ i : ℕ,
      Fintype.card ((Vertex i × Fin (3*R.n)) ⊕ (Vertex i × Fin (3*R.n))) * k =
        Fintype.card (Vertex i × (R.F.PortType × Fin R.M)) ∧
      g^i ≤ Fintype.card (Vertex i × (R.F.PortType × Fin R.M)) ∧
      Fintype.card (Vertex i × (R.F.PortType × Fin R.M)) ≤ D₁ * g^i ∧
      (∀ r, (R.array i r).card = 6) ∧
      (∀ v, (univ.filter fun r => v ∈ R.array i r).card = 6*k) ∧
      IndependentTo (R.array i)
        (2 * ⌊c * (Fintype.card (Vertex i × (R.F.PortType × Fin R.M)) : ℝ)⌋₊) ∧
      Nonempty ((Vertex i × Fin (6*R.n)) × Fin k ≃ Vertex i × (R.F.PortType × Fin R.M)) := by
  obtain ⟨R⟩ := Stable.Tanner.recipes hk
  have hn := R.hn
  have hM := R.pos
  -- the local partition fixes the number of ports
  have hports : Fintype.card R.F.PortType * R.M = 6*R.n*k := by
    have := Fintype.card_congr R.partition
    simp only [Fintype.card_prod, Fintype.card_fin] at this
    linarith
  refine ⟨R, 1 / (12 * R.n * k * R.M), ExpanderFamily.growth, 6*R.n*k, by positivity,
    ExpanderFamily.growth_gt_one, fun i => ?_⟩
  have hrows : Fintype.card (Vertex i × (R.F.PortType × Fin R.M)) = 6*R.n*k * ExpanderFamily.growth^i := by
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, ExpanderFamily.card_vertex]
    calc ExpanderFamily.growth^i * (Fintype.card R.F.PortType * R.M)
        = ExpanderFamily.growth^i * (6*R.n*k) := by rw [hports]
      _ = 6*R.n*k * ExpanderFamily.growth^i := by ring
  have hcols : Fintype.card ((Vertex i × Fin (3*R.n)) ⊕ (Vertex i × Fin (3*R.n))) * k =
      Fintype.card (Vertex i × (R.F.PortType × Fin R.M)) := by
    rw [hrows, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, ExpanderFamily.card_vertex]; ring
  have hrow (r : Vertex i × (R.F.PortType × Fin R.M)) : (R.array i r).card = 6 := by
    have hat (j : Vertex i × (R.F.PortType × Fin R.M)) :
        (Stable.Tanner.atEnd R.localRows j).card = 3 := by
      rw [Stable.Tanner.atEnd, card_image_of_injective _ (Prod.mk_right_injective j.1)]
      exact R.triple _
    rw [Stable.Tanner.Recipe.array, Stable.Tanner.checks, card_disjSum, hat, hat]
  refine ⟨hcols, ?_, ?_, hrow, ?_, ?_, ⟨R.group i⟩⟩
  · rw [hrows]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  · rw [hrows]
  · -- at most `6k` ones in each column, and `6` in each row: so exactly `6k` in each column
    have hle (v : (Vertex i × Fin (3*R.n)) ⊕ (Vertex i × Fin (3*R.n))) :
        (univ.filter fun r => v ∈ R.array i r).card ≤ 6*k := Stable.Tanner.usage _ _ R.occ v
    have hcount : ∑ v, (univ.filter fun r => v ∈ R.array i r).card =
        ∑ r, (R.array i r).card := by
      simp only [card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← card_filter, filter_mem_eq_inter, univ_inter]
    have htot : ∑ v, (univ.filter fun r => v ∈ R.array i r).card =
        ∑ _v : (Vertex i × Fin (3*R.n)) ⊕ (Vertex i × Fin (3*R.n)), 6*k := by
      rw [hcount]
      simp only [hrow, sum_const, card_univ, smul_eq_mul, ← hcols]
      ring
    exact fun v => (Finset.sum_eq_sum_iff_of_le (fun v _ => hle v)).mp htot v (mem_univ v)
  · apply R.independent_at
    have hV : (0:ℝ) < (Fintype.card (Vertex i) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hc : 1 / (12 * (R.n:ℝ) * k * R.M) *
        (Fintype.card (Vertex i × (R.F.PortType × Fin R.M)) : ℝ) =
        (Fintype.card (Vertex i) : ℝ) / (2 * R.M) := by
      rw [hrows, ExpanderFamily.card_vertex]; push_cast
      field_simp
      ring
    have hfl := Nat.floor_le (by positivity :
      (0:ℝ) ≤ 1 / (12 * (R.n:ℝ) * k * R.M) *
        (Fintype.card (Vertex i × (R.F.PortType × Fin R.M)) : ℝ))
    rw [hc] at hfl ⊢
    have hM' : (0:ℝ) < R.M := by exact_mod_cast hM
    have key : (2 * R.M * ⌊(Fintype.card (Vertex i) : ℝ) / (2 * R.M)⌋₊ : ℝ) ≤
        (Fintype.card (Vertex i) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hfl (by positivity : (0:ℝ) ≤ 2 * R.M)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    exact_mod_cast key

end Explicit

section Applications
open Finset Lemmata.ExtendedFormulations
open scoped Classical

/-- **Main Theorem 3 (Appendix A).** For each problem and each guarantee or factor in the stated
range there are `L`, a constant and, for all large `n`, a system matrix with `L n` equations on
`3 n` variables (`CSP.System`) such that linear and semidefinite formulations need size at least
`exp(c n)`: Max-E3-LIN-2 with guarantees `(c, s)`, `1/2 < s`, `c < 1`, and at factors `1 ≤ α < 2`;
Max-3-SAT on the `8 L n` clauses written on the scopes of the equations, with guarantees `(c, s)`,
`7/8 < s`, `c < 1`, and at factors `1 ≤ α < 8/7`; maximum-weight stable set on the conflict graph,
of maximum degree at most `8 + 24 L`, at factors `1 ≤ α < 2`; minimum-weight vertex cover on it at
factors `1 ≤ α < 7/6`; and set cover with sets of frequency two and hitting all pairs of a fixed
family at factors `1 ≤ α < 7/6`. -/
theorem csp_bounds :
    (∀ {s c : ℝ}, 1/2 < s → c < 1 →
      ∃ (L : ℕ) (κ : ℝ), 0 < L ∧ 0 < κ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ S : Fin (L*n) → Finset (Fin (3*n)), CSP.System L n S ∧
          (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤
            fcSDP 1 (CSP.sat S) (fun _ => c * ((L*n : ℕ) : ℝ)) (fun _ => s * ((L*n : ℕ) : ℝ)) ∧
          (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤
            fcLP 1 (CSP.sat S) (fun _ => c * ((L*n : ℕ) : ℝ)) (fun _ => s * ((L*n : ℕ) : ℝ))) ∧
    (∀ {α : ℝ}, 1 ≤ α → α < 2 →
      ∃ (L : ℕ) (c : ℝ), 0 < L ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ S : Fin (L*n) → Finset (Fin (3*n)), CSP.System L n S ∧
          (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ fcSDP 1 (CSP.sat S) (fun b => α * CSP.opt S b) (CSP.opt S) ∧
          (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ fcLP 1 (CSP.sat S) (fun b => α * CSP.opt S b) (CSP.opt S)) ∧
    (∀ {s c : ℝ}, 7/8 < s → c < 1 →
      ∃ (L : ℕ) (κ : ℝ), 0 < L ∧ 0 < κ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ S : Fin (L*n) → Finset (Fin (3*n)), CSP.System L n S ∧
          Fintype.card (CSP.Pattern S) = 8*(L*n) ∧
          (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤
            fcSDP 1 (CSP.clauses S) (fun W => c * W.card) (fun W => s * W.card) ∧
          (⌈Real.exp (κ*n)⌉₊ : ℕ∞) ≤
            fcLP 1 (CSP.clauses S) (fun W => c * W.card) (fun W => s * W.card)) ∧
    (∀ {α : ℝ}, 1 ≤ α → α < 8/7 →
      ∃ (L : ℕ) (c : ℝ), 0 < L ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ S : Fin (L*n) → Finset (Fin (3*n)), CSP.System L n S ∧
          Fintype.card (CSP.Pattern S) = 8*(L*n) ∧ (∀ b, (CSP.reject S b).card = 4*(L*n)) ∧
          (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤
            fcSDP 1 (CSP.clauses S) (fun W => α * CSP.clauseOpt S W) (CSP.clauseOpt S) ∧
          (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤
            fcLP 1 (CSP.clauses S) (fun W => α * CSP.clauseOpt S W) (CSP.clauseOpt S)) ∧
    (∀ {α : ℝ}, 1 ≤ α → α < 2 →
      ∃ (L : ℕ) (c : ℝ), 0 < L ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ S : Fin (L*n) → Finset (Fin (3*n)), CSP.System L n S ∧
          Fintype.card (CSP.Pattern S) = 8*(L*n) ∧ Stable.Bounded (CSP.conflict S) (8 + 24*L) ∧
          (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ Stable.fcSD (CSP.conflict S) α ∧
          (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ fcIndependentSet (CSP.conflict S) α) ∧
    (∀ {α : ℝ}, 1 ≤ α → α < 7/6 →
      ∃ (L : ℕ) (c : ℝ), 0 < L ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ S : Fin (L*n) → Finset (Fin (3*n)), CSP.System L n S ∧
          Fintype.card (CSP.Pattern S) = 8*(L*n) ∧ Stable.Bounded (CSP.conflict S) (8 + 24*L) ∧
          (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ CSP.fcSDCover (CSP.conflict S) α ∧
          (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ fcVertexCover (CSP.conflict S) α) ∧
    (∀ {α : ℝ}, 1 ≤ α → α < 7/6 →
      ∃ (L : ℕ) (c : ℝ), 0 < L ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        ∃ S : Fin (L*n) → Finset (Fin (3*n)), CSP.System L n S ∧
          Fintype.card (CSP.Pattern S) = 8*(L*n) ∧
          (∀ e, (univ.filter fun v => e ∈ CSP.star (CSP.conflict S) v).card = 2) ∧
          (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ CSP.fcSDSetCover (CSP.star (CSP.conflict S)) α ∧
          (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ CSP.fcSetCover (CSP.star (CSP.conflict S)) α ∧
          (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ CSP.fcSDHitting (CSP.conflict S).edgeSet α ∧
          (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ CSP.fcHitting (CSP.conflict S).edgeSet α) :=
  ⟨CSP.xor_guarantees, CSP.xor_bounds, CSP.sat_guarantees, CSP.sat_bounds, CSP.stable_bounds,
    CSP.cover_bounds, CSP.setcover_bounds⟩

/-- **Main Theorem 4 (Theorems B.1 and B.3).** For every factor `a ≥ 1` a fixed recipe yields
graphs on `N` vertices of bounded degree whose stable set problem within factor `a` needs linear
and semidefinite formulations of size `exp(c N)`, for all large `N`; at factor one, odd
subdivisions of sparse graphs give the Sparse Graph Conjecture; and there are knapsack polytopes
with `m` items of linear and semidefinite extension complexity `exp(Ω(m))`. -/
theorem stable_bounds :
    (∀ a : ℝ, 1 ≤ a → ∃ (k : ℕ) (R : Stable.Tanner.Recipe k) (c : ℝ), 0 < c ∧
      ∃ N₀, ∀ N : ℕ, N₀ ≤ N → Nonempty (R.Labels N) ∧ ∀ H : R.Labels N,
        Stable.Bounded H.graph (k*6*(6*k)*2^(k*6)) ∧
        (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ sdpRank (Stable.table H.graph a) ∧
        (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ Stable.fcSD H.graph a ∧
        (⌈Real.exp (c*N)⌉₊ : ℕ∞) ≤ fcIndependentSet H.graph a) ∧
    (∃ (D : ℕ) (c : ℝ), 0 < c ∧ ∃ N₀, ∀ n : ℕ, N₀ ≤ n →
      ∃ T : SimpleGraph (Fin n), Stable.Bounded T D ∧ Fintype.card (Stable.Edge T) ≤ n*D ∧
        ∀ ℓ : ℕ,
        (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ fcIndependentSet (Stable.Odd.graph T ℓ) 1 ∧
        (⌈Real.exp (c*n)⌉₊ : ℕ∞) ≤ Stable.fcSD (Stable.Odd.graph T ℓ) 1) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ n₀, ∀ n : ℕ, n₀ ≤ n →
      ∃ (I : Type) (_ : Fintype I) (_ : DecidableEq I) (w : I → ℕ) (b : ℕ),
        n ≤ Fintype.card I ∧ (∀ i, 0 < w i) ∧
        (⌈Real.exp (c * Fintype.card I)⌉₊ : ℕ∞) ≤ xcPSD (Stable.knapsack w b) ∧
        (⌈Real.exp (c * Fintype.card I)⌉₊ : ℕ∞) ≤ xc (Stable.knapsack w b)) :=
  ⟨Stable.Tanner.explicit, Stable.sparse_graph_conjecture, Stable.knapsack_exponential⟩

end Applications

section TSP
open Real (exp)

/-- **Main Theorem 5 (Theorem C.1).** There are `c > 0` and `N₀` such that for `N ≥ N₀` cities
every linear or semidefinite formulation within the stated factor has size at least `exp(c N)`:
symmetric `(1,2)`-metrics in which every city has at most four neighbours at distance one, factor
`1.0088`; shortest-path metrics of connected graphs of maximum degree three, factor `1.00588`; and
of connected cubic graphs (`regular = true`, `N` even), factor `1.00353`; the graphic bounds also
for distances truncated at two (`clip = true`). -/
theorem tsp_bounds :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
    (∀ N : ℕ, N₀ ≤ N →
      ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R] (α : ℝ),
        1 ≤ α → α ≤ 10088/10000 →
          (FixedHost.Rank.Local.LPOn (N := N) (FixedHost.Rank.Paired.Bounded 4) E R α →
            exp (c*N) ≤ Fintype.card R) ∧
          (FixedHost.Rank.Local.SDPOn (N := N) (FixedHost.Rank.Paired.Bounded 4) E R α →
            exp (c*N) ≤ Fintype.card R)) ∧
    (∀ (N : ℕ) (regular : Bool),
      N₀ ≤ N → (regular = true → N%2 = 0) →
      ∀ (P R : Type) [AddCommGroup P] [Module ℝ P] [Fintype R]
        (clip : Bool) (α : ℝ), 1 ≤ α → α ≤ (if regular then 1.00353 else 1.00588) →
        (FixedHost.Rank.Graphic.LP
            (FixedHost.Rank.Graphic.prices (V := Fin N) (FixedHost.Rank.Graphic.Allowed regular)
              clip) P R α → exp (c*N) ≤ Fintype.card R) ∧
        (FixedHost.Rank.Graphic.SDP
            (FixedHost.Rank.Graphic.prices (V := Fin N) (FixedHost.Rank.Graphic.Allowed regular)
              clip) P R α → exp (c*N) ≤ Fintype.card R)) := by
  obtain ⟨c₁, hc₁, N₁, h₁⟩ := FixedHost.Rank.Paired.sparse_exponential
  obtain ⟨c₂, hc₂, N₂, h₂⟩ := FixedHost.Rank.Graphic.exponential_graphic
  have hexp (N : ℕ) {c' : ℝ} (hc : min c₁ c₂ ≤ c') : exp (min c₁ c₂ * N) ≤ exp (c' * N) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _))
  refine ⟨min c₁ c₂, lt_min hc₁ hc₂, max N₁ N₂, fun N hN E R _ _ _ α h1 h2 => ?_,
    fun N regular hN hreg P R _ _ _ clip α h1 h2 => ?_⟩
  · obtain ⟨hl, hs⟩ := h₁ N (le_of_max_le_left hN) E R α h1 h2
    exact ⟨fun h => (hexp N (min_le_left _ _)).trans (hl h),
      fun h => (hexp N (min_le_left _ _)).trans (hs h)⟩
  · obtain ⟨hl, hs⟩ := h₂ N regular (le_of_max_le_right hN) hreg P R clip α h1 h2
    exact ⟨fun h => (hexp N (min_le_right _ _)).trans (hl h),
      fun h => (hexp N (min_le_right _ _)).trans (hs h)⟩

end TSP

section Matroids
open Finset Filter
open FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid FixedHost.Rank.SplitMatroid.Power
open scoped Classical
open Real (exp log)

namespace HighRate.Family

/-- **Main Theorem 6 (Theorem D.1).** The explicit matroids `explicitMatroid C N` on `N`
elements, for every admissible choice `C` of the inner codes (such choices exist), satisfy: for every factor
`1 ≤ b < 2`, the bounds `Tower.Bounds` for maximum-weight bases and independent sets, linear and
semidefinite, with exponent `c N / nearLog N`; the trade-off for minimum-cost bases at every
factor; exponential size for exact extensions of the base and independence polytopes; a linear
program with `2 N + 1` inequalities within factor two; and the explicit independence test
`explicitTest` decides independence. Here `nearLog N` is of order
`(log N)^(5/2) (log log N)^3`. -/
theorem matroid_bounds :
    Nonempty (∀ n, Choice (ratio n) n) ∧
    (∀ {b : ℝ}, 1 ≤ b → b < 2 →
      ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (C : ∀ n, Choice (ratio n) n), ∀ N ≥ N₀,
        Tower.Bounds b (c / nearLog N) (explicitMatroid C N)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (C : ∀ n, Choice (ratio n) n), ∀ N ≥ N₀,
      Tradeoff (c / nearLog N) N (explicitMatroid C N)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (C : ∀ n, Choice (ratio n) n), ∀ N ≥ N₀,
      exactSize (explicitMatroid C N) (c / nearLog N)) ∧
    (∃ N₀ : ℕ, ∀ (C : ∀ n, Choice (ratio n) n), ∀ N ≥ N₀,
      Fintype.card (BoxRows (Fin N)) = 2 * N + 1 ∧ ∃ m : ℕ,
      (∀ I : Finset (Fin N), (explicitMatroid C N).Indep ↑I → Feasible (boxCard m) (point I)) ∧
      ∀ (w : Fin N → ℝ), (∀ i, 0 ≤ w i) → ∀ p : Fin N → ℝ, Feasible (boxCard m) p →
        ∃ B : Finset (Fin N), (explicitMatroid C N).IsBase ↑B ∧
          ∑ i, w i * p i ≤ 2 * ∑ i ∈ B, w i) ∧
    (∀ (C : ∀ n, Choice (ratio n) n) (N : ℕ) (W : Finset (Fin N)),
      explicitTest C N W = true ↔ (explicitMatroid C N).Indep W) :=
  ⟨choices_exist.1, fun hb1 hb => explicit_max hb1 hb, explicit_min, explicit_exact, explicit_factor_two,
    explicit_test⟩

end HighRate.Family

end Matroids


end Lemmata.BoundedIndependence
