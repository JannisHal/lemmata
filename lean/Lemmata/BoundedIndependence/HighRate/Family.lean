module

public import Lemmata.BoundedIndependence.HighRate.Lower
public import Lemmata.BoundedIndependence.HighRate.Oracle
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! The explicit families of Theorems D.1 and D.2 at one level. For `h = n + 1` and an integer
`a ≥ 2` take `K = 2^h` nodes (the whole field `GF(2^h)`), `k = ⌊K/a⌋`, inner words of length
`L = a h` over `Q = 16 a` letters agreeing in fewer than `h` positions, `D = L - h` and
`d = ⌊(K - k) D / 2⌋`. The grid has `K L Q` elements; any larger ground set `Fin N` is padded.
Theorem D.1 uses `a = max 2 ⌊log₂ h⌋`, the explicit part of Theorem D.2 a fixed `a`. -/
noncomputable section
open Finset
open FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid
open scoped Classical
open Real (exp log)
set_option linter.unusedSectionVars false
namespace HighRate
namespace Family

/-- The bit length `h = n + 1`. -/
abbrev bits (n : ℕ) : ℕ := n + 1
/-- The inner-code ratio of Theorem D.1, `a = max 2 ⌊log₂ h⌋`. -/
def ratio (n : ℕ) : ℕ := max 2 (Nat.log 2 (bits n))
abbrev nodeCount (n : ℕ) : ℕ := 2 ^ bits n
abbrev len (a n : ℕ) : ℕ := a * bits n
abbrev letters (a : ℕ) : ℕ := 16 * a
abbrev degree (a n : ℕ) : ℕ := nodeCount n / a
abbrev dist (a n : ℕ) : ℕ := len a n - bits n
abbrev deficiency (a n : ℕ) : ℕ := (nodeCount n - degree a n) * dist a n / 2
abbrev rank (a n : ℕ) : ℕ := nodeCount n * len a n
abbrev grid (a n : ℕ) : ℕ := nodeCount n * len a n * letters a

lemma ratio_ge (n : ℕ) : 2 ≤ ratio n := le_max_left _ _

abbrev GF (n : ℕ) := GaloisField 2 (bits n)
instance gfFinite (n : ℕ) : Fintype (GF n) := Fintype.ofFinite _

lemma card_gf (n : ℕ) : Fintype.card (GF n) = 2 ^ bits n := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 (bits n) (Nat.succ_ne_zero n)

/-- Bits of a symbol. -/
def serial (n : ℕ) : Cube (Fin (bits n)) ≃ GF n :=
  Fintype.equivOfCardEq (by rw [card_gf, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin])

/-- The nodes: all field elements. -/
def nodes (n : ℕ) : Fin (nodeCount n) ≃ GF n := (Fintype.equivFinOfCardEq (card_gf n)).symm

variable {a : ℕ} (ha : 2 ≤ a)
include ha

/-- The inner code: `2^h` words of length `a h` over `16 a` letters, any two agreeing in fewer
than `h` positions (`exists_words`). -/
def inner (n : ℕ) : GF n → (Fin (len a n) → Fin (letters a)) :=
  (Classical.choose (exists_words a (bits n) (le_trans (by norm_num) ha)
    (nodeCount n) le_rfl)) ∘ (Fintype.equivFinOfCardEq (card_gf n))

lemma inner_far (n : ℕ) (b c : GF n) (hbc : b ≠ c) :
    agree (inner ha n b) (inner ha n c) < bits n :=
  Classical.choose_spec (exists_words a (bits n) (le_trans (by norm_num) ha)
    (nodeCount n) le_rfl) _ _ (fun h => hbc ((Fintype.equivFinOfCardEq (card_gf n)).injective h))

omit ha in
/-- **The data of one level**: an enumeration of the field as nodes, a serialization of the
field into bits, and an inner code whose words pairwise agree in fewer than `h` positions. All
bounds below hold for every choice, in particular for a deterministic construction. -/
structure Choice (a n : ℕ) where
  nodes : Fin (nodeCount n) ≃ GF n
  serial : Cube (Fin (bits n)) ≃ GF n
  inner : GF n → (Fin (len a n) → Fin (letters a))
  far : ∀ b c, b ≠ c → agree (inner b) (inner c) < bits n

/-- One choice, with the inner code obtained by counting. -/
def Choice.default (n : ℕ) : Choice a n :=
  ⟨Family.nodes n, Family.serial n, Family.inner ha n, Family.inner_far ha n⟩

omit ha in
lemma degree_le (a n : ℕ) : degree a n ≤ nodeCount n := Nat.div_le_self _ _

theorem admissible {n : ℕ} (C : Choice a n) :
    Admissible (nodeCount n) (bits n) (degree a n) (deficiency a n) C.inner where
  hL := Nat.le_mul_of_pos_left _ (by omega)
  inner := C.far
  room := Nat.mul_div_le _ _
  kK := degree_le a n

omit ha in
/-- The grid embedded into a ground set of size at least the grid. -/
def embed (a n N : ℕ) (hN : grid a n ≤ N) :
    Fin (nodeCount n) × Fin (len a n) × Fin (letters a) ↪ Fin N :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by
    simpa [Fintype.card_prod, Fintype.card_fin, mul_assoc] using hN))

/-- **The matroid at level `n` on `Fin N`.** -/
def mat {n : ℕ} (C : Choice a n) (N : ℕ) (hN : grid a n ≤ N) : Matroid (Fin N) :=
  matroid C.nodes (e := embed a n N hN) (σ := C.serial) (admissible ha C)

omit ha in
/-- **The independence test at level `n`.** -/
def test {n : ℕ} (C : Choice a n) (N : ℕ) (hN : grid a n ≤ N) (W : Finset (Fin N)) : Bool :=
  check C.nodes (degree a n) (deficiency a n) (dist a n) (embed a n N hN) C.inner C.serial W

theorem test_iff {n : ℕ} (C : Choice a n) (N : ℕ) (hN : grid a n ≤ N) (W : Finset (Fin N)) :
    test C N hN W = true ↔ (mat ha C N hN).Indep W :=
  check_indep (admissible ha C) rfl W

/-! ### Elementary estimates for the parameters -/

lemma grid_pos (n : ℕ) : 0 < grid a n := by
  unfold grid len letters nodeCount; have : 0 < a := by omega
  positivity

lemma rank_pos (n : ℕ) : 0 < rank a n := by
  unfold rank len nodeCount; have : 0 < a := by omega
  positivity

/-- `2d ≥ (K - k) D - 1` and `D = (a - 1) h`, so `d/m ≥ 1/2 - 1/a - 1/m`. -/
lemma deficiency_ratio (n : ℕ) :
    (1:ℝ)/2 - 1/(a : ℝ) - 1/(rank a n : ℝ) ≤ (deficiency a n : ℝ) / (rank a n : ℝ) := by
  have hK : (0:ℝ) < (nodeCount n : ℝ) := by positivity
  have hh : (0:ℝ) < (bits n : ℝ) := by positivity
  have ha' : (2:ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have hm : (rank a n : ℝ) = (nodeCount n : ℝ) * (a : ℝ) * (bits n : ℝ) := by
    simp only [rank, len]; push_cast; ring
  have hk : (degree a n : ℝ) ≤ (nodeCount n : ℝ) / (a : ℝ) := by
    rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self (nodeCount n) a
  have hD : (dist a n : ℝ) = ((a : ℝ) - 1) * (bits n : ℝ) := by
    have : dist a n = (a - 1) * bits n := by simp only [dist, len]; rw [Nat.sub_one_mul]
    rw [this]; push_cast [Nat.cast_sub (by omega : 1 ≤ a)]; ring
  have h2d : ((nodeCount n : ℝ) - degree a n) * dist a n ≤ 2 * (deficiency a n : ℝ) + 1 := by
    have h1 : (nodeCount n - degree a n) * dist a n ≤ deficiency a n * 2 + 1 := by
      have := Nat.lt_div_mul_add (a := (nodeCount n - degree a n) * dist a n) (b := 2) (by norm_num)
      simp only [deficiency]; omega
    have h' : (((nodeCount n - degree a n) * dist a n : ℕ) : ℝ) ≤ deficiency a n * 2 + 1 := by
      exact_mod_cast h1
    rw [Nat.cast_mul, Nat.cast_sub (degree_le a n)] at h'
    linarith
  rw [hD] at h2d
  have hDn : (0:ℝ) ≤ ((a : ℝ) - 1) * (bits n : ℝ) := by nlinarith
  have hmono : ((nodeCount n : ℝ) - nodeCount n / a) * (((a : ℝ) - 1) * bits n) ≤
      ((nodeCount n : ℝ) - degree a n) * (((a : ℝ) - 1) * bits n) :=
    mul_le_mul_of_nonneg_right (by linarith) hDn
  have hexp : ((nodeCount n : ℝ) - nodeCount n / a) * (((a : ℝ) - 1) * bits n) =
      (nodeCount n : ℝ) * a * bits n - 2 * (nodeCount n * bits n) +
        nodeCount n * bits n / a := by
    field_simp; ring
  have hpos : (0:ℝ) ≤ (nodeCount n : ℝ) * bits n / a := by positivity
  have hrank : (0:ℝ) < rank a n := by rw [hm]; positivity
  rw [le_div_iff₀ hrank]
  have e : (1/2 - 1/(a : ℝ) - 1/(rank a n : ℝ)) * (rank a n : ℝ) =
      (nodeCount n : ℝ) * a * bits n / 2 - nodeCount n * bits n - 1 := by
    rw [hm]; field_simp
  rw [e]
  linarith

end Family
end HighRate
