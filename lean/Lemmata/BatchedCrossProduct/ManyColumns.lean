module

public import Lemmata.BatchedCrossProduct.Certificate
public import Lemmata.BatchedCrossProduct.Koszul

@[expose] public section

set_option autoImplicit false
open scoped BigOperators
open Lemmata.TensorRank

namespace Lemmata.BatchedCrossProduct

/-- Dimensions of the m-column cross-product tensor `T_{K,m} ∈ K^3 ⊗ K^{3×m} ⊗ K^{3×m}`. -/
abbrev ShapeMany (m : ℕ) (i : Fin 3) := Fin (match i.val with | 0 => 3 | _ + 1 => 3 * m)

abbrev CrossTensorMany (K : Type*) (m : ℕ) := Tensor K (Fin 3) (ShapeMany m)

/-- Row and column coordinates in row-major ordering (`row * m + col`). -/
def rowMany {m : ℕ} (b : Fin (3 * m)) : Fin 3 := b.divNat
def colMany {m : ℕ} (b : Fin (3 * m)) : Fin m := b.modNat

@[simp] theorem rowMany_finProdFinEquiv {m : ℕ} (r : Fin 3) (k : Fin m) :
    rowMany (finProdFinEquiv (r, k)) = r :=
  congrArg Prod.fst (finProdFinEquiv.left_inv (r, k))

@[simp] theorem colMany_finProdFinEquiv {m : ℕ} (r : Fin 3) (k : Fin m) :
    colMany (finProdFinEquiv (r, k)) = k :=
  congrArg Prod.snd (finProdFinEquiv.left_inv (r, k))

theorem eq_of_rowMany_colMany {m : ℕ} {b c : Fin (3 * m)}
    (hr : rowMany b = rowMany c) (hc : colMany b = colMany c) : b = c := by
  apply finProdFinEquiv.symm.injective
  exact Prod.ext hr hc

def coordMany {m : ℕ} (a : Fin 3) (b c : Fin (3 * m)) : (i : Fin 3) → ShapeMany m i :=
  Fin.cases (motive := ShapeMany m) a ![b, c]

@[simp] theorem coordMany_zero {m : ℕ} (a : Fin 3) (b c : Fin (3 * m)) :
    coordMany a b c 0 = a := rfl
@[simp] theorem coordMany_one {m : ℕ} (a : Fin 3) (b c : Fin (3 * m)) :
    coordMany a b c 1 = b := rfl
@[simp] theorem coordMany_two {m : ℕ} (a : Fin 3) (b c : Fin (3 * m)) :
    coordMany a b c 2 = c := rfl

def factorsMany {K : Type*} {m : ℕ} (a : Fin 3 → K) (b c : Fin (3 * m) → K) :
    (i : Fin 3) → ShapeMany m i → K :=
  Fin.cases (motive := fun i => ShapeMany m i → K) a ![b, c]

@[simp] theorem pure_factorsMany_apply {K : Type*} [CommMonoid K] {m : ℕ}
    (a : Fin 3 → K) (b c : Fin (3 * m) → K) (x : (i : Fin 3) → ShapeMany m i) :
    Tensor.pure (factorsMany a b c) x = a (x 0) * b (x 1) * c (x 2) := by
  rw [Tensor.pure, Fin.prod_univ_three]
  rfl

@[simp] theorem pure_coordMany_apply {K : Type*} [CommMonoid K] {m : ℕ}
    (v : (i : Fin 3) → ShapeMany m i → K) (a : Fin 3) (b c : Fin (3 * m)) :
    Tensor.pure v (coordMany a b c) = v 0 a * v 1 b * v 2 c := by
  rw [Tensor.pure, Fin.prod_univ_three]
  rfl

/-- Tensor for multiplying a 3×3 cross-product (alternating) matrix by a 3×m matrix. -/
def tensorMany (K : Type*) [Ring K] (m : ℕ) : CrossTensorMany K m := fun x =>
  if colMany (x 1) = colMany (x 2) then eps (x 0) (rowMany (x 1)) (rowMany (x 2)) else 0

@[simp] theorem tensorMany_coord {K : Type*} [Ring K] {m : ℕ}
    (a : Fin 3) (b c : Fin (3 * m)) :
    tensorMany K m (coordMany a b c) =
      (if colMany b = colMany c then eps a (rowMany b) (rowMany c) else 0) := rfl

/-- The two-column specialization agrees with `tensor`. -/
theorem tensorMany_two (K : Type*) [Ring K] : tensorMany K 2 = tensor K := by
  funext x
  simp only [tensorMany, tensor, colMany, rowMany, col, row, Fin.divNat, Fin.modNat, Fin.ext_iff]
  rfl

abbrev FlatIndexMany (m : ℕ) := Fin 3 × Fin (3 * m)

/-- Koszul flattening of an m-column tensor, a `(9m) × (9m)` matrix. -/
def flattenMany {K : Type*} [Ring K] {m : ℕ} (T : CrossTensorMany K m) :
    Matrix (FlatIndexMany m) (FlatIndexMany m) K :=
  fun x y => ∑ a, eps x.1 a y.1 * T (coordMany a y.2 x.2)

/-- Twice the block-diagonal inverse of `flattenMany (tensorMany K m)`. -/
def inverse2Many (K : Type*) [Ring K] (m : ℕ) :
    Matrix (FlatIndexMany m) (FlatIndexMany m) K :=
  fun x y => if colMany x.2 = colMany y.2 then
    (if x.1 = rowMany x.2 ∧ y.1 = rowMany y.2 then 1 else 0) -
      (if x.1 = rowMany y.2 ∧ rowMany x.2 = y.1 then 2 else 0)
    else 0

def inverseMany (K : Type*) [Field K] (m : ℕ) :
    Matrix (FlatIndexMany m) (FlatIndexMany m) K :=
  fun x y => (2 : K)⁻¹ * inverse2Many K m x y

private theorem block_mul_inverse2 {K : Type*} [CommRing K] (i j rc rb : Fin 3) :
    (∑ u : Fin 3, ∑ r : Fin 3,
      (∑ a : Fin 3, eps i a u * eps a r rc) *
        ((if u = r ∧ j = rb then (1 : K) else 0) -
          (if u = rb ∧ r = j then 2 else 0))) =
      if i = j ∧ rc = rb then (2 : K) else 0 := by
  fin_cases i <;> fin_cases j <;> fin_cases rc <;> fin_cases rb <;>
    norm_num [eps, Fin.sum_univ_succ]

theorem mul_inverse2Many {K : Type*} [CommRing K] (m : ℕ) :
    flattenMany (tensorMany K m) * inverse2Many K m =
      (fun x y => if x = y then (2 : K) else 0) := by
  ext ⟨i, c⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type]
  have hre : ∀ u : Fin 3,
      (∑ d : Fin (3 * m),
        flattenMany (tensorMany K m) (i, c) (u, d) * inverse2Many K m (u, d) (j, b)) =
      ∑ r : Fin 3, ∑ k : Fin m,
        (if k = colMany c then ∑ a : Fin 3, eps i a u * eps a r (rowMany c) else 0) *
        (if k = colMany b then
          ((if u = r ∧ j = rowMany b then (1 : K) else 0) -
            (if u = rowMany b ∧ r = j then 2 else 0)) else 0) := by
    intro u
    rw [← Fintype.sum_equiv finProdFinEquiv _ _ (fun _ => rfl), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun k _ => ?_
    simp only [flattenMany, tensorMany_coord, inverse2Many,
      rowMany_finProdFinEquiv, colMany_finProdFinEquiv]
    by_cases hkc : k = colMany c <;> simp [hkc]
  simp_rw [hre]
  by_cases hcb : colMany c = colMany b
  · have heq : ((i, c) = (j, b)) ↔ (i = j ∧ rowMany c = rowMany b) := by
      constructor
      · rintro ⟨rfl, rfl⟩
        exact ⟨rfl, rfl⟩
      · rintro ⟨rfl, hr⟩
        exact Prod.ext rfl (eq_of_rowMany_colMany hr hcb)
    rw [if_congr heq rfl rfl, ← block_mul_inverse2 i j (rowMany c) (rowMany b)]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun r _ => ?_
    rw [hcb]
    simp [Finset.sum_ite_eq']
  · have hne : (i, c) ≠ (j, b) := fun h => hcb (congrArg (fun p : FlatIndexMany m => colMany p.2) h)
    simp only [hne, ↓reduceIte]
    refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hkc : k = colMany c
    · simp [hkc, hcb]
    · simp [hkc]

theorem mul_inverseMany {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (m : ℕ) :
    flattenMany (tensorMany K m) * inverseMany K m = 1 := by
  ext x y
  calc
    (flattenMany (tensorMany K m) * inverseMany K m) x y =
        (2 : K)⁻¹ * (flattenMany (tensorMany K m) * inverse2Many K m) x y := by
      simp only [Matrix.mul_apply, inverseMany, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = (1 : Matrix (FlatIndexMany m) (FlatIndexMany m) K) x y := by
      rw [mul_inverse2Many]
      by_cases h : x = y <;> simp [Matrix.one_apply, h, h2]

private def termUMany {K : Type*} [Field K] {m r : ℕ}
    (w : Fin r → K) (v : Fin r → (i : Fin 3) → ShapeMany m i → K)
    (P : Fin r → Matrix (Fin 3) (Fin 2) K) :
    Matrix (FlatIndexMany m) (Fin r × Fin 2) K :=
  fun x z => (w z.1 * v z.1 2 x.2) * P z.1 x.1 z.2

private def termVMany {K : Type*} [Field K] {m r : ℕ}
    (v : Fin r → (i : Fin 3) → ShapeMany m i → K)
    (Q : Fin r → Matrix (Fin 2) (Fin 3) K) :
    Matrix (Fin r × Fin 2) (FlatIndexMany m) K :=
  fun z y => Q z.1 z.2 y.1 * v z.1 1 y.2

private theorem factor_of_rankLEMany {K : Type*} [Field K] {m r : ℕ}
    {T : CrossTensorMany K m} (h : T.RankLE r) :
    ∃ U : Matrix (FlatIndexMany m) (Fin r × Fin 2) K,
      ∃ V : Matrix (Fin r × Fin 2) (FlatIndexMany m) K, flattenMany T = U * V := by
  obtain ⟨w, v, ht⟩ := h
  choose P Q hpq using fun j : Fin r => J_factor (v j 0)
  refine ⟨termUMany w v P, termVMany v Q, ?_⟩
  ext x y
  have hc (a : Fin 3) : T (coordMany a y.2 x.2) =
      ∑ j, w j * (v j 0 a * v j 1 y.2 * v j 2 x.2) := by
    rw [ht]
    simp only [pure_coordMany_apply]
  simp only [flattenMany, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [hc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  calc
    (∑ a, eps x.1 a y.1 * (w j * (v j 0 a * v j 1 y.2 * v j 2 x.2))) =
        (w j * v j 1 y.2 * v j 2 x.2) * J (v j 0) x.1 y.1 := by
      unfold J
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ k : Fin 2, termUMany w v P x (j, k) * termVMany v Q (j, k) y := by
      rw [hpq j, Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [termUMany, termVMany]
      ring

/-- Koszul flattening lower bound for the m-column cross-product tensor:
    `⌈9m / 2⌉ ≤ rank_K(T_{K,m})` over every field of characteristic different from two. -/
theorem nine_mul_div_two_le_rank {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (m : ℕ) :
    (9 * m + 1) / 2 ≤ (tensorMany K m).rank := by
  obtain ⟨U, V, hUV⟩ := factor_of_rankLEMany (Tensor.rankLE_rank (tensorMany K m))
  have hfull := Matrix.rank_mul_le_left (flattenMany (tensorMany K m)) (inverseMany K m)
  rw [mul_inverseMany h2 m, Matrix.rank_one] at hfull
  have hprod := Matrix.rank_mul_le_left U V
  rw [← hUV] at hprod
  have hw := Matrix.rank_le_card_width U
  have hsize : 3 * (3 * m) ≤ (tensorMany K m).rank * 2 := by
    have h := hfull.trans (hprod.trans hw)
    simpa [FlatIndexMany, Fintype.card_prod] using h
  omega

/-! ### Matching upper bound via pairing columns -/

private def slice1 (K : Type*) [Ring K] {m : ℕ} (k : Fin m) : CrossTensorMany K m := fun x =>
  if colMany (x 1) = k ∧ colMany (x 2) = k then eps (x 0) (rowMany (x 1)) (rowMany (x 2)) else 0

private def slice2 (K : Type*) [Ring K] {m : ℕ} (k₀ k₁ : Fin m) : CrossTensorMany K m := fun x =>
  if (colMany (x 1) = k₀ ∧ colMany (x 2) = k₀) ∨ (colMany (x 1) = k₁ ∧ colMany (x 2) = k₁) then
    eps (x 0) (rowMany (x 1)) (rowMany (x 2))
  else 0

private def tensorPrefix (K : Type*) [Ring K] {m : ℕ} (n : ℕ) : CrossTensorMany K m := fun x =>
  if colMany (x 1) = colMany (x 2) ∧ (colMany (x 1)).val < n then
    eps (x 0) (rowMany (x 1)) (rowMany (x 2))
  else 0

private theorem certificate5 {K : Type*} [CommRing K] (a rb rc : Fin 3) :
    (∑ j : Fin 5, w10 (K := K) ⟨j.val, by omega⟩ * A10 (K := K) ⟨j.val, by omega⟩ a *
      B10 (K := K) ⟨j.val, by omega⟩ ⟨2 * rb.val, by omega⟩ *
      C10 (K := K) ⟨j.val, by omega⟩ ⟨2 * rc.val, by omega⟩) =
      (2 : K) * eps a rb rc := by
  fin_cases a <;> fin_cases rb <;> fin_cases rc <;>
    (simp [w10, A10, B10, C10, eps, Fin.sum_univ_succ]; try ring)

private theorem rankLE_slice1 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    {m : ℕ} (k : Fin m) : (slice1 K k).RankLE 5 := by
  refine ⟨fun j => (2 : K)⁻¹ * w10 ⟨j.val, by omega⟩,
    fun j => factorsMany (A10 ⟨j.val, by omega⟩)
      (fun b => if colMany b = k then B10 ⟨j.val, by omega⟩ ⟨2 * (rowMany b).val, by omega⟩ else 0)
      (fun c => if colMany c = k then C10 ⟨j.val, by omega⟩ ⟨2 * (rowMany c).val, by omega⟩ else 0),
    ?_⟩
  funext x
  simp only [slice1, pure_factorsMany_apply]
  by_cases h1 : colMany (x 1) = k <;> by_cases h2c : colMany (x 2) = k
  · simp only [h1, h2c, and_self, ↓reduceIte]
    have hsum :
        (∑ j : Fin 5, (2 : K)⁻¹ * w10 ⟨j.val, by omega⟩ *
          (A10 ⟨j.val, by omega⟩ (x 0) *
            B10 ⟨j.val, by omega⟩ ⟨2 * (rowMany (x 1)).val, by omega⟩ *
            C10 ⟨j.val, by omega⟩ ⟨2 * (rowMany (x 2)).val, by omega⟩)) =
        (2 : K)⁻¹ * (∑ j : Fin 5, w10 ⟨j.val, by omega⟩ * A10 ⟨j.val, by omega⟩ (x 0) *
          B10 ⟨j.val, by omega⟩ ⟨2 * (rowMany (x 1)).val, by omega⟩ *
          C10 ⟨j.val, by omega⟩ ⟨2 * (rowMany (x 2)).val, by omega⟩) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hsum, certificate5]
    field_simp [h2]
  · simp [h1, h2c]
  · simp [h1, h2c]
  · simp [h1, h2c]

private def liftTwo {K : Type*} [Ring K] {m : ℕ} (k₀ k₁ : Fin m)
    (f : Fin 6 → K) (b : Fin (3 * m)) : K :=
  if colMany b = k₀ then f ⟨2 * (rowMany b).val, by omega⟩
  else if colMany b = k₁ then f ⟨2 * (rowMany b).val + 1, by omega⟩
  else 0

private theorem rankLE_slice2 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (s : K) (hs : 3 * s^2 + 1 = 0) {m : ℕ} {k₀ k₁ : Fin m} (hne : k₀ ≠ k₁) :
    (slice2 K k₀ k₁).RankLE 9 := by
  obtain ⟨w, v, hv⟩ := rankLE_nine h2 s hs
  refine ⟨w, fun j => factorsMany (v j 0) (liftTwo k₀ k₁ (v j 1)) (liftTwo k₀ k₁ (v j 2)), ?_⟩
  funext x
  have heval (b c : Fin 6) :
      (∑ j : Fin 9, w j * (v j 0 (x 0) * v j 1 b * v j 2 c)) =
        tensor K (coord (x 0) b c) := by
    have h := congrFun hv (coord (x 0) b c)
    simpa only [pure_coord_apply, mul_assoc] using h.symm
  simp only [slice2, pure_factorsMany_apply, liftTwo]
  by_cases hb0 : colMany (x 1) = k₀
  · by_cases hc0 : colMany (x 2) = k₀
    · simp only [hb0, hc0, and_self, true_or, ↓reduceIte]
      rw [heval]
      simp [tensor_coord, row, col]
    · by_cases hc1 : colMany (x 2) = k₁
      · simp only [hb0, hc1, hne, hne.symm, and_false, false_and, or_self, ↓reduceIte]
        rw [heval]
        simp [tensor_coord, col]
      · simp [hb0, hc0, hc1]
  · by_cases hb1 : colMany (x 1) = k₁
    · by_cases hc0 : colMany (x 2) = k₀
      · simp only [hb1, hc0, hne, hne.symm, and_false, false_and, or_self, ↓reduceIte]
        rw [heval]
        simp [tensor_coord, col]
      · by_cases hc1 : colMany (x 2) = k₁
        · simp only [hb1, hc1, hne.symm, and_self, or_true, ↓reduceIte]
          rw [heval]
          simp only [tensor_coord, row, col]
          have hmod : ∀ r : Fin 3, (2 * r.val + 1) % 2 = 1 := fun _ => by omega
          have hdiv : ∀ r : Fin 3, (⟨(2 * r.val + 1) / 2, by omega⟩ : Fin 3) = r :=
            fun r => Fin.ext (by dsimp; omega)
          simp [hmod, hdiv]
        · simp [hb1, hc0, hc1]
    · simp [hb0, hb1]

private theorem rankLE_tensorPrefix {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (s : K) (hs : 3 * s^2 + 1 = 0) {m : ℕ} :
    ∀ n : ℕ, n ≤ m → (tensorPrefix K (m := m) n).RankLE ((9 * n + 1) / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hnm
    match n with
    | 0 =>
      have h0 : tensorPrefix K (m := m) 0 = 0 := by
        funext x
        simp [tensorPrefix]
      rw [h0]
      exact Tensor.rankLE_zero 0
    | 1 =>
      let z0 : Fin m := ⟨0, by omega⟩
      have h1 : tensorPrefix K (m := m) 1 = slice1 K z0 := by
        funext x
        simp only [tensorPrefix, slice1]
        have hiff : (colMany (x 1) = colMany (x 2) ∧ (colMany (x 1)).val < 1) ↔
            (colMany (x 1) = z0 ∧ colMany (x 2) = z0) := by
          constructor
          · rintro ⟨he, hlt⟩
            have h0 : colMany (x 1) = z0 := Fin.ext (by dsimp [z0]; omega)
            exact ⟨h0, he.symm.trans h0⟩
          · rintro ⟨h1, h2⟩
            exact ⟨h1.trans h2.symm, by rw [h1]; dsimp [z0]; omega⟩
        rw [if_congr hiff rfl rfl]
      rw [h1]
      exact rankLE_slice1 h2 z0
    | k + 2 =>
      let k0 : Fin m := ⟨k, by omega⟩
      let k1 : Fin m := ⟨k + 1, by omega⟩
      have hk0v : k0.val = k := rfl
      have hk1v : k1.val = k + 1 := rfl
      have hprev := ih k (by omega) (by omega)
      have hne : k0 ≠ k1 := fun heq => by
        have := congrArg Fin.val heq
        omega
      have hpair := rankLE_slice2 h2 s hs hne
      have hadd := hprev.add hpair
      have hEq : tensorPrefix K (m := m) (k + 2) =
          tensorPrefix K (m := m) k + slice2 K k0 k1 := by
        funext x
        simp only [tensorPrefix, slice2, Pi.add_apply]
        by_cases he : colMany (x 1) = colMany (x 2)
        · rw [he]
          by_cases hlt : (colMany (x 2)).val < k
          · have hlt2 : (colMany (x 2)).val < k + 2 := by omega
            have hnk0 : colMany (x 2) ≠ k0 := fun h => by
              have := congrArg Fin.val h; omega
            have hnk1 : colMany (x 2) ≠ k1 := fun h => by
              have := congrArg Fin.val h; omega
            simp [hlt, hlt2, hnk0, hnk1]
          · by_cases hk0 : colMany (x 2) = k0
            · simp [hk0, hk0v]
            · by_cases hk1 : colMany (x 2) = k1
              · simp [hk1, hk1v]
              · have hlt2 : ¬ (colMany (x 2)).val < k + 2 := by
                  intro h
                  have hv : (colMany (x 2)).val = k ∨ (colMany (x 2)).val = k + 1 := by omega
                  rcases hv with hv | hv
                  · exact hk0 (Fin.ext (by omega))
                  · exact hk1 (Fin.ext (by omega))
                simp [hlt, hlt2, hk0, hk1]
        · have hn1 : ¬ (colMany (x 1) = k0 ∧ colMany (x 2) = k0) := by
            rintro ⟨h1, h2⟩; exact he (h1.trans h2.symm)
          have hn2 : ¬ (colMany (x 1) = k1 ∧ colMany (x 2) = k1) := by
            rintro ⟨h1, h2⟩; exact he (h1.trans h2.symm)
          simp [he, hn1, hn2]
      rw [hEq]
      have hnum : (9 * k + 1) / 2 + 9 = (9 * (k + 2) + 1) / 2 := by omega
      rwa [hnum] at hadd

/-- Upper bound `rank_K(T_{K,m}) ≤ ⌈9m / 2⌉` when `3s^2 + 1 = 0` has a solution in `K`. -/
theorem rankLE_many_columns {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (s : K) (hs : 3 * s^2 + 1 = 0) (m : ℕ) :
    (tensorMany K m).RankLE ((9 * m + 1) / 2) := by
  have hEq : tensorPrefix K (m := m) m = tensorMany K m := by
    funext x
    simp [tensorPrefix, tensorMany, (colMany (x 1)).isLt]
  rw [← hEq]
  exact rankLE_tensorPrefix h2 s hs m (le_refl m)

/-- Exact rank `rank_K(T_{K,m}) = ⌈9m / 2⌉` for every `m` over every field of
    characteristic different from two containing a solution of `3s^2 + 1 = 0`. -/
theorem rank_many_columns {K : Type*} [Field K] (h2 : (2 : K) ≠ 0)
    (s : K) (hs : 3 * s^2 + 1 = 0) (m : ℕ) :
    (tensorMany K m).rank = (9 * m + 1) / 2 :=
  le_antisymm
    ((Tensor.rank_le_iff _ _).mpr (rankLE_many_columns h2 s hs m))
    (nine_mul_div_two_le_rank h2 m)

/-- Lower bound for every field of characteristic different from two, and exact
    rank `⌈9m / 2⌉` for every `m` whenever `3s^2 + 1 = 0` has a solution in `K`. -/
theorem many_columns_rank {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (m : ℕ) :
    (9 * m + 1) / 2 ≤ (tensorMany K m).rank ∧
    ((∃ s : K, 3 * s^2 + 1 = 0) → (tensorMany K m).rank = (9 * m + 1) / 2) :=
  ⟨nine_mul_div_two_le_rank h2 m, fun ⟨s, hs⟩ => rank_many_columns h2 s hs m⟩

end Lemmata.BatchedCrossProduct
