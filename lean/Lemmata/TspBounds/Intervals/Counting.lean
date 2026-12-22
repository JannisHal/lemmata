module

public import Lemmata.TspBounds.Intervals.Room

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Each color partitions all the rows into pairs on its own lists.
The arithmetic-geometric mean inequality for three terms separates
the three colors. No independence or girth hypothesis enters this count. -/

namespace Intervals
open Finset
open FixedHost.Rank.Paired

abbrev Switch (U : Type) (l : ℕ) := (Color × U) × Fin l
abbrev Codes (J U : Type) (l : ℕ) :=
  ((Color × U) → Bool) × (J → Bool) × (Color → U → Bits l)

/-- Reordering a row string in each of the three colors preserves the
product of the row weights. -/
structure Layout (J U : Type) (l : ℕ) [Fintype J] [Fintype U] where
  read : Color → ((J → Bool) ≃ (U → Pairs l))
  preserve : ∀ c f, (∏ j, wt (f j)) = ∏ u, rows (read c f u)

lemma three (a b c : ℕ) : 3*(a*b*c) ≤ a^3+b^3+c^3 := by
  zify
  have h : (0:ℤ) ≤ (a+b+c:ℤ)*(((a:ℤ)-b)^2 + ((b:ℤ)-c)^2 + ((c:ℤ)-a)^2) := by
    positivity
  linarith

namespace Layout
variable {J U : Type} [Fintype J] [Fintype U] [DecidableEq J] [DecidableEq U] {l : ℕ}
    (P : Layout J U l)

def one (c : Color) (f : J → Bool) := ∏ u, total false (P.read c f u)

def tally (z : Codes J U l) :=
  (∏ j, wt (z.2.1 j)) * ∏ c, ∏ u, mass false (P.read c z.2.1 u) (z.2.2 c u)

lemma single (c : Color) :
    (∑ f : J → Bool, (∏ j, wt (f j)) * (P.one c f)^3) ≤
      (2 * 202118086^l)^Fintype.card U := by
  let G (x : Pairs l) := rows x * (total false x)^3
  have he (f : J → Bool) :
      (∏ j, wt (f j)) * (P.one c f)^3 = ∏ u, G (P.read c f u) := by
    rw [P.preserve c f, one, ← prod_pow, ← prod_mul_distrib]
  simp_rw [he]
  rw [Equiv.sum_comp (P.read c) (fun v => ∏ u, G (v u)),
    ← Fintype.prod_sum (fun (_ : U) (x : Pairs l) => G x), prod_const, card_univ]
  exact Nat.pow_le_pow_left (cube_bound l) _

lemma mix :
    (∑ f : J → Bool, (∏ j, wt (f j)) * ∏ c, P.one c f) ≤
      (2 * 202118086^l)^Fintype.card U := by
  apply Nat.le_of_mul_le_mul_left _ (show (0:ℕ) < 3 by decide)
  rw [mul_sum]
  have h (f : J → Bool) :
      3 * ((∏ j, wt (f j)) * ∏ c, P.one c f) ≤
        ∑ c, (∏ j, wt (f j)) * (P.one c f)^3 := by
    rw [← mul_sum, mul_left_comm, Fin.prod_univ_three, Fin.sum_univ_three]
    exact Nat.mul_le_mul_left _ (three _ _ _)
  refine le_trans (sum_le_sum fun f _ => h f) ?_
  rw [sum_comm]
  exact le_trans (sum_le_sum (fun c _ => P.single c)) (by simp [Color])

lemma upper :
    (∑ z : Codes J U l, P.tally z) ≤
      2^(3*Fintype.card U) * (2 * 202118086^l)^Fintype.card U := by
  have he (f : J → Bool) :
      (∑ q : Color → U → Bits l,
        (∏ j, wt (f j)) * ∏ c, ∏ u, mass false (P.read c f u) (q c u)) =
        (∏ j, wt (f j)) * ∏ c, P.one c f := by
    rw [← mul_sum, ← Fintype.prod_sum (fun c (v : U → Bits l) =>
      ∏ u, mass false (P.read c f u) (v u))]
    simp only [one, total, Fintype.prod_sum]
  rw [Fintype.sum_prod_type]
  simp only [tally, Fintype.sum_prod_type, he, sum_const, card_univ,
    Fintype.card_fun, Fintype.card_bool, Fintype.card_prod, nsmul_eq_mul]
  exact Nat.mul_le_mul_left _ P.mix

end Layout
end Intervals
