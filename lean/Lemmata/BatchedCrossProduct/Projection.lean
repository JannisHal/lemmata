module

public import Lemmata.BatchedCrossProduct.Saturation
public import Lemmata.BatchedCrossProduct.Pairing

@[expose] public section

set_option autoImplicit false

namespace Lemmata.BatchedCrossProduct

open Matrix Lemmata.TensorRank

variable {K : Type*} [Field K]

/-- Contract the two columns of a row-major factor against a covector. -/
def project (p : Fin 3 → K) (b : Fin 6 → K) (k : Fin 2) : K :=
  ∑ t : Fin 3, p t * b ⟨2 * t.val + k.val, by omega⟩

def mixed (b c : Fin 6 → K) (p q : Fin 3 → K) : K :=
  project p b ⬝ᵥ project q c - 2 * (project p c ⬝ᵥ project q b)

private theorem mixed_neg (b c : Fin 6 → K) (p q : Fin 3 → K) :
    mixed b c p (-q) = -mixed b c p q := by
  have h (v : Fin 6 → K) : project (-q) v = -project q v := by
    funext k
    simp [project, Finset.sum_neg_distrib]
  simp [mixed, h, dotProduct_neg]
  ring

/-- Contracting the middle inverse gives one half of the projected product. -/
private theorem contract_inverse (b c : Fin 6 → K) (p q : Fin 3 → K) :
    (∑ y : FlatIndex, (∑ x : FlatIndex, (p x.1 * b x.2) * inverse K x y) *
        (c y.2 * q y.1)) = (2 : K)⁻¹ * mixed b c p q := by
  simp [inverse, inverse2, mixed, project, dotProduct, Fintype.sum_prod_type,
    Fin.sum_univ_succ, row, col]
  ring

/-- The two rows of each chart give a rank factorization of its cross matrix.
Selecting a pair of blocks of the inverse product retains the individual factors. -/
theorem chart_equations (h2 : (2 : K) ≠ 0) (w : Fin 9 → K)
    (v : Fin 9 → (k : Fin 3) → Shape k → K)
    (ht : tensor K = fun x => ∑ i, w i * Tensor.pure (v i) x)
    (p n : Fin 9 → Fin 3 → K) (ha : ∀ i, crossProduct (p i) (n i) = v i 0)
    (i j : Fin 9) :
    let b := v i 1
    let c := fun k => w j * v j 2 k
    let d : K := if i = j then 2 else 0
    mixed b c (p i) (n j) = d ∧ mixed b c (n i) (p j) = -d ∧
      mixed b c (n i) (n j) = 0 := by
  dsimp only
  let P k := leftChart (p k) (n k)
  let Q k := rightChart (p k) (n k)
  have hf := (factor_terms_with w v ht P Q (fun k => ha k ▸ chart_factor (p k) (n k))).1
  have hb := saturated_block h2 _ _ hf i j
  let b := v i 1
  let c := fun k => w j * v j 2 k
  have entry (k l : Fin 2) :
      (2 : K)⁻¹ * mixed b c (Q i k) (fun t => P j t l) =
        ((if i = j then 1 else 0) : Matrix (Fin 2) (Fin 2) K) k l := by
    rw [← hb, ← contract_inverse]
    rfl
  have e00 : (2 : K)⁻¹ * mixed b c (p i) (n j) = _ := entry 0 0
  have e11 : (2 : K)⁻¹ * mixed b c (n i) (-(p j)) = _ := entry 1 1
  have e10 : (2 : K)⁻¹ * mixed b c (n i) (n j) = _ := entry 1 0
  rw [mixed_neg] at e11
  change mixed b c (p i) (n j) = _ ∧ mixed b c (n i) (p j) = _ ∧ mixed b c (n i) (n j) = _
  by_cases hij : i = j <;> simp [hij, h2] at e00 e11 e10 ⊢ <;>
    (try field_simp [h2] at e00) <;> (try field_simp [h2] at e11) <;> exact ⟨e00, by first | exact e11 | linear_combination -e11, e10⟩

/-- Dotting the chart's cross product with the column normal gives the projected minor. -/
def columnNormal (b : Fin 6 → K) : Fin 3 → K :=
  crossProduct ![b 0,b 2,b 4] ![b 1,b 3,b 5]

theorem projected_minor (p n : Fin 3 → K) (b : Fin 6 → K) :
    crossProduct p n ⬝ᵥ columnNormal b = wedge (project p b) (project n b) := by
  rw [columnNormal, cross_dot_cross]
  rfl

end Lemmata.BatchedCrossProduct
