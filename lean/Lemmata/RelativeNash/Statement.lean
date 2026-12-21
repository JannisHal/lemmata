module

public import Lemmata.RelativeNash.Sharp
public import Lemmata.RelativeNash.SharpLower
public import Lemmata.RelativeNash.MultiUpper
public import Lemmata.RelativeNash.MultiLower
public import Lemmata.RelativeNash.Empirical

/-!
# The Complexity of Relative Approximate Nash Equilibria: the statements

Each proposition states one result of the entry; `Main.lean` proves them.

Mixed strategies are nonnegative real vectors summing to one. In the two-player statements
the first argument of each payoff array is the action of the player who receives the
payoff, so `B j i` is player two's payoff when player two plays `j` and player one plays `i`.
`Small k x` says that `x` puts positive weight on at most `k` actions, and `suppSize x`
counts them.
-/

@[expose] public section

namespace Lemmata.RelativeNash

open Multi MonitorGame Binary

/-- Main Theorem 2, upper bound: a relative `ε`-approximate equilibrium with support at most
`k + 1` on each side exists whenever `2^34 ln(1 + n ε³) ≤ k ε³`. -/
def TwoPlayerUpper : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    {A : I → J → ℝ} {B : J → I → ℝ} {ε : ℝ} {n k : ℕ},
    (∀ i j, 0 ≤ A i j) → (∀ j i, 0 ≤ B j i) → 0 < ε → ε ≤ 1 →
    Fintype.card I ≤ n → Fintype.card J ≤ n → 0 < k →
    2 ^ 34 * Real.log (1 + n * ε ^ 3) ≤ (k : ℝ) * ε ^ 3 →
    ∃ x y, RelativeANE ε A B x y ∧ Small (k + 1) x ∧ Small (k + 1) y

/-- Main Theorem 2 and Theorem 4.1, lower bound: for `3ε + 4δ < 1` some win-lose `n × n`
game forces, in every profile with relative error `ε` and additive error `δ`, both supports
to satisfy `ln(1 + n u) ≤ 921600 · |supp| · u` with `u = max((ε+δ)³, (ε+δ)δ)`. -/
def TwoPlayerLower : Prop :=
  ∀ {n : ℕ} {ε δ : ℝ}, 0 < n → 0 ≤ ε → 0 ≤ δ → 0 < ε + δ → 3 * ε + 4 * δ < 1 →
    ∃ A B : Fin n → Fin n → ℝ, WinLose A B ∧
      ∀ p q, HybridANE ε δ A B p q →
        Large (hybridScale ε δ) p ∧ Large (hybridScale ε δ) q

/-- Main Theorem 3, upper bound: for `k ≥ 2` players, support at most `K + k - 1` per player
suffices whenever `2^34 ln(1 + k n u) ≤ K u` with `u = ε^(k+1) / (8 k² (4(k-1))^(k-1))`. -/
def MultiUpper : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {A : ι → Multi.Pure α → ℝ} {ε : ℝ} {n K : ℕ},
    (∀ i s, 0 ≤ A i s) → 2 ≤ Fintype.card ι → 0 < ε → ε ≤ 1 →
    (∀ i, Fintype.card (α i) ≤ n) → 0 < K →
    2 ^ 34 * Real.log (1 + ((Fintype.card ι * n : ℕ) : ℝ) *
      multiScale (Fintype.card ι) ε 0) ≤ (K : ℝ) * multiScale (Fintype.card ι) ε 0 →
    ∃ x : Mixed α, RelANE ε A x ∧ ∀ i, Small (K + (Fintype.card ι - 1)) (x i)

/-- Main Theorem 3, lower bound: for `k = s + 2 ≥ 3` players and `0 < ε < 1/3`, some game
with payoffs in `[0,1]` and `n` actions per player forces the players `none` and `some none`
to satisfy `ln(1 + n u) ≤ c · |supp| · u` with `u = ε² / d*` and
`d* = max(1/ε, min(ε^(-(k-1)), log₂(2n)))`. -/
def MultiLower : Prop :=
  ∀ {s n : ℕ} {ε : ℝ}, 1 ≤ s → 0 < n → 0 < ε → ε < 1 / 3 →
    ∃ A : Role s → Multi.Pure (fun _ : Role s => Fin n) → ℝ,
      (∀ i σ, 0 ≤ A i σ ∧ A i σ ≤ 1) ∧
      ∀ x : Mixed (fun _ : Role s => Fin n), RelANE ε A x →
        let dstar := max (min ((1 / ε) ^ (s + 1)) (Real.logb 2 (2 * n))) (1 / ε)
        let u := ε ^ 2 / dstar
        Real.log (1 + n * u) ≤ multiCost s ε * suppSize (x none) * u ∧
        Real.log (1 + n * u) ≤ multiCost s ε * suppSize (x (some none)) * u

/-- Main Theorem 1: each player independently playing the empirical distribution of their
own actions in some list of `T` pure profiles is a relative `ε`-approximate equilibrium,
whenever `64 ln(4k(n+1)) ≤ T ε² (ε/(2(k-1)))^(k-1)`. -/
def ListLength : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {A : ι → Multi.Pure α → ℝ} {n : ℕ} {ε : ℝ} {T : ℕ},
    (∀ i s, 0 ≤ A i s) → 2 ≤ Fintype.card ι → (∀ i, Fintype.card (α i) ≤ n) →
    0 < ε → ε < 1 → 0 < T →
    64 * Real.log (4 * (Fintype.card ι * (n + 1))) ≤
      T * ε ^ 2 * (ε / (2 * ((Fintype.card ι : ℝ) - 1))) ^ (Fintype.card ι - 1) →
    ∃ ω : Fin T → Multi.Pure α, RelANE ε A (emp ω)

/-- Lemma 3.1 (reservation). For a mixed profile `b` and `0 ≤ t ≤ 1` there is a profile `p`
whose supported actions are best responses to `x = (1-t) p + t b`. The mixture `x` is a
relative `t`-approximate equilibrium. -/
def Reservation : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {α : ι → Type}
    [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nonempty (α i)]
    {A : ι → Multi.Pure α → ℝ} {b : Mixed α} {t : ℝ},
    (∀ i s, 0 ≤ A i s) → Dist b → 0 ≤ t → t ≤ 1 →
    ∃ p : Mixed α, Dist p ∧ (∀ i, p i ∈ replies (dev A (mixP t p b) i)) ∧
      RelANE t A (mixP t p b)

end Lemmata.RelativeNash
