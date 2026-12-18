module

public import Lemmata.BoundedIndependence.Method.Blocks
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! **Second-order cone formulations (the paragraph after Corollary 4.4).** The Lorentz cone
`{(x, z) ∈ ℝ^m × ℝ : ‖x‖ ≤ z}` is the projection of the set of all `(x, z, a)` with
`∑ a_i ≤ z` and `[[a_i, x_i], [x_i, z]] ⪰ 0` for every `i`. A formulation with `q` linear
inequalities and Lorentz cones of dimensions `m_j + 1` therefore gives, after adding the
variables `a`, a block-diagonal semidefinite formulation with blocks of orders one and two and
`∑ r_i^2 ≤ q + 4 D`, where `D = ∑ (m_j + 1)` is the total dimension of the cones, and
Corollary 4.4 (`Method.block_solutions`) gives the bound `C (1 + q + 4 D)`. -/
noncomputable section
open Finset FixedHost FixedHost.Rank Lemmata.ExtendedFormulations
open scoped BigOperators Matrix
open Real (exp)
namespace Method

section Small

/-- A `1 × 1` matrix is positive semidefinite iff its entry is nonnegative. -/
lemma posSemidef_one_iff (A : Matrix (Fin 1) (Fin 1) ℝ) : A.PosSemidef ↔ 0 ≤ A 0 0 := by
  constructor
  · intro h; exact h.diag_nonneg
  · intro h
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.conjTranspose_apply]
    · simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, star_trivial]
      nlinarith [mul_nonneg h (sq_nonneg (x 0))]

/-- A symmetric `2 × 2` matrix is positive semidefinite iff its diagonal entries and its
determinant are nonnegative. -/
lemma posSemidef_two_iff (a b c : ℝ) :
    (!![a, b; b, c]).PosSemidef ↔ 0 ≤ a ∧ 0 ≤ c ∧ b^2 ≤ a*c := by
  have hq : ∀ x : Fin 2 → ℝ, star x ⬝ᵥ (!![a, b; b, c] *ᵥ x) =
      a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2 := fun x => by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
      Matrix.cons_val_fin_one]
    ring
  constructor
  · intro h
    have key : ∀ u v : ℝ, 0 ≤ a * u^2 + 2 * b * u * v + c * v^2 := fun u v => by
      have := h.dotProduct_mulVec_nonneg ![u, v]
      rw [hq] at this
      simpa using this
    have ha : 0 ≤ a := by simpa using key 1 0
    have hc : 0 ≤ c := by simpa using key 0 1
    refine ⟨ha, hc, ?_⟩
    rcases hc.lt_or_eq with hc' | hc'
    · have h' : 0 ≤ c * (a * c - b^2) := by nlinarith [key c (-b)]
      nlinarith [(mul_nonneg_iff_of_pos_left hc').1 h']
    · subst hc'
      have h1 := key (b / (a + 1)) (-1)
      have hpos : 0 < a + 1 := by linarith
      have h2 : 0 ≤ (a + 1)^2 * (a * (b / (a + 1))^2 + 2 * b * (b / (a + 1)) * (-1) + 0 * (-1)^2) :=
        mul_nonneg (sq_nonneg _) h1
      have h3 : (a + 1)^2 * (a * (b / (a + 1))^2 + 2 * b * (b / (a + 1)) * (-1) + 0 * (-1)^2) =
          -(b^2 * (a + 2)) := by field_simp; ring
      rw [h3] at h2
      nlinarith [sq_nonneg b]
  · rintro ⟨ha, hc, hb⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    · rw [hq]
      rcases ha.lt_or_eq with ha' | ha'
      · have : 0 ≤ a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + c * x 1 ^ 2) := by
          nlinarith [sq_nonneg (a * x 0 + b * x 1), mul_nonneg (sub_nonneg.2 hb) (sq_nonneg (x 1))]
        exact (mul_nonneg_iff_of_pos_left ha').1 this
      · subst ha'
        have hb0 : b = 0 := by nlinarith [sq_nonneg b]
        subst hb0
        nlinarith [sq_nonneg (x 1)]

end Small

section BlockPSD
variable {ι : Type} [Fintype ι] {r : ι → ℕ}

/-- A block-diagonal matrix with positive semidefinite diagonal blocks is positive
semidefinite. -/
lemma posSemidef_of_blocks {A : Matrix (Σ i, Fin (r i)) (Σ i, Fin (r i)) ℝ} (hA : BlockDiag A)
    (hb : ∀ i, (blk A i).PosSemidef) : A.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext ⟨i, u⟩ ⟨j, v⟩
    rw [Matrix.conjTranspose_apply, star_trivial]
    by_cases hij : i = j
    · subst hij
      have := (hb i).1.apply u v
      simpa [blk, star_trivial] using this
    · rw [hA ⟨j, v⟩ ⟨i, u⟩ (Ne.symm hij), hA ⟨i, u⟩ ⟨j, v⟩ hij]
  · have hsplit : star x ⬝ᵥ (A *ᵥ x) =
        ∑ i, star (fun u => x ⟨i, u⟩) ⬝ᵥ (blk A i *ᵥ fun u => x ⟨i, u⟩) := by
      simp only [dotProduct, Matrix.mulVec, blk, Matrix.submatrix_apply, Pi.star_apply,
        star_trivial]
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun i _ => sum_congr rfl fun u _ => ?_
      congr 1
      rw [Fintype.sum_sigma, sum_eq_single_of_mem i (mem_univ i)
        (fun j _ hj => sum_eq_zero fun v _ => by rw [hA ⟨i, u⟩ ⟨j, v⟩ (Ne.symm hj), zero_mul])]
    rw [hsplit]
    exact sum_nonneg fun i _ => (hb i).dotProduct_mulVec_nonneg _

end BlockPSD

section Lorentz

/-- The Lorentz cone `{(x, z) : ∑ x_i^2 ≤ z^2, 0 ≤ z}` of dimension `m + 1`. -/
def Lorentz (m : ℕ) : Set ((Fin m → ℝ) × ℝ) := {v | ∑ i, v.1 i ^ 2 ≤ v.2 ^ 2 ∧ 0 ≤ v.2}

/-- The blocks `[[a_i, x_i], [x_i, z]] ⪰ 0` with `∑ a_i ≤ z` put `(x, z)` in the cone. -/
lemma lorentz_of_blocks {m : ℕ} (x : Fin m → ℝ) (z : ℝ) (a : Fin m → ℝ) (hs : ∑ i, a i ≤ z)
    (hb : ∀ i, 0 ≤ a i ∧ 0 ≤ z ∧ x i ^ 2 ≤ a i * z) : (x, z) ∈ Lorentz m := by
  have hz : 0 ≤ z := (sum_nonneg fun i _ => (hb i).1).trans hs
  refine ⟨?_, hz⟩
  calc ∑ i, x i ^ 2 ≤ ∑ i, a i * z := sum_le_sum fun i _ => (hb i).2.2
    _ = (∑ i, a i) * z := by rw [sum_mul]
    _ ≤ z * z := mul_le_mul_of_nonneg_right hs hz
    _ = z ^ 2 := by ring

/-- Conversely, `a_i = x_i^2 / z` (zero if `z = 0`) gives the blocks. -/
lemma blocks_of_lorentz {m : ℕ} {x : Fin m → ℝ} {z : ℝ} (h : (x, z) ∈ Lorentz m) :
    ∑ i, x i ^ 2 / z ≤ z ∧ ∀ i, 0 ≤ x i ^ 2 / z ∧ 0 ≤ z ∧ x i ^ 2 ≤ x i ^ 2 / z * z := by
  obtain ⟨h1, hz⟩ := h
  rcases hz.lt_or_eq with hz' | hz'
  · refine ⟨?_, fun i => ⟨by positivity, hz, by rw [div_mul_cancel₀ _ hz'.ne']⟩⟩
    rw [← sum_div, div_le_iff₀ hz']; nlinarith
  · subst hz'
    have hx : ∀ i, x i ^ 2 = 0 := fun i => by
      have := single_le_sum (fun j _ => sq_nonneg (x j)) (mem_univ i)
      nlinarith [sq_nonneg (x i)]
    exact ⟨by simp, fun i => ⟨by simp, le_rfl, by simp [hx i]⟩⟩

end Lorentz

section Formulations
variable {Inst Sol V : Type} [AddCommGroup V] [Module ℝ V] {q t : ℕ} {m : Fin t → ℕ}

/-- The feasible region of a second-order cone formulation: an affine subspace, `q` linear
inequalities and Lorentz cones of dimensions `m_j + 1`. -/
def socRegion (L : AffineSubspace ℝ V) (s : Fin q → V →ᵃ[ℝ] ℝ)
    (K : ∀ j, V →ᵃ[ℝ] (Fin (m j) → ℝ) × ℝ) : Set V :=
  {x | x ∈ L ∧ (∀ i, 0 ≤ s i x) ∧ ∀ j, K j x ∈ Lorentz (m j)}

/-- A **second-order cone formulation** with guarantees `(C, S)`, in the sense of
Definition 2.3 with the cone replaced by a product of a nonnegative orthant and Lorentz
cones. -/
def IsSOCFormulationOf (τ : ℝ) (val : Inst → Sol → ℝ) (Cg Sd : Inst → ℝ)
    (L : AffineSubspace ℝ V) (s : Fin q → V →ᵃ[ℝ] ℝ) (K : ∀ j, V →ᵃ[ℝ] (Fin (m j) → ℝ) × ℝ)
    (p : Sol → V) (wf : Inst → V →ᵃ[ℝ] ℝ) : Prop :=
  (∀ a, p a ∈ socRegion L s K) ∧ ∀ f, IsSoundInstance τ val Sd f →
    (∀ a, wf f (p a) = val f a) ∧ ∀ x ∈ socRegion L s K, τ * wf f x ≤ τ * Cg f

variable (m)

/-- The added variables `a_{j,i}`. -/
abbrev Aux := (Σ j : Fin t, Fin (m j)) → ℝ

/-- The blocks: one of order one per inequality, and per cone one of order one for
`∑ a_i ≤ z` and one of order two for every coordinate. -/
abbrev SocIdx := Fin q ⊕ (Σ j : Fin t, Option (Fin (m j)))

/-- The orders of the blocks. -/
def socOrder : SocIdx (q := q) m → ℕ
  | Sum.inl _ => 1
  | Sum.inr ⟨_, none⟩ => 1
  | Sum.inr ⟨_, some _⟩ => 2

variable {m}

/-- The added variable `a_{j,i}` as an affine function. -/
def auxVar (j : Fin t) (i : Fin (m j)) : V × Aux m →ᵃ[ℝ] ℝ :=
  ((LinearMap.proj (⟨j, i⟩ : Σ j, Fin (m j))).comp (LinearMap.snd ℝ V (Aux m))).toAffineMap

/-- The sum `∑_i a_{j,i}` of the added variables of the cone `j`. -/
def auxSum (j : Fin t) : V × Aux m →ᵃ[ℝ] ℝ :=
  (LinearMap.comp (∑ i : Fin (m j),
      (LinearMap.proj (R := ℝ) (φ := fun _ : (Σ j, Fin (m j)) => ℝ) (⟨j, i⟩ : Σ j, Fin (m j))))
    (LinearMap.snd ℝ V (Aux m))).toAffineMap

lemma auxSum_apply (j : Fin t) (z : V × Aux m) : auxSum j z = ∑ i, z.2 ⟨j, i⟩ := by
  simp [auxSum]

/-- The last coordinate `z` of the cone `j`. -/
def coneTop (K : ∀ j, V →ᵃ[ℝ] (Fin (m j) → ℝ) × ℝ) (j : Fin t) : V × Aux m →ᵃ[ℝ] ℝ :=
  (AffineMap.snd.comp (K j)).comp AffineMap.fst

/-- The coordinate `x_i` of the cone `j`. -/
def coneCoord (K : ∀ j, V →ᵃ[ℝ] (Fin (m j) → ℝ) × ℝ) (j : Fin t) (i : Fin (m j)) :
    V × Aux m →ᵃ[ℝ] ℝ :=
  ((LinearMap.proj i : (Fin (m j) → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp (AffineMap.fst.comp (K j))).comp
    AffineMap.fst

/-- The entries of the diagonal blocks, indexed by the block and two positions. -/
def socEntry (s : Fin q → V →ᵃ[ℝ] ℝ) (K : ∀ j, V →ᵃ[ℝ] (Fin (m j) → ℝ) × ℝ) :
    SocIdx (q := q) m → ℕ → ℕ → V × Aux m →ᵃ[ℝ] ℝ
  | Sum.inl i, _, _ => (s i).comp AffineMap.fst
  | Sum.inr ⟨j, none⟩, _, _ => coneTop K j - auxSum j
  | Sum.inr ⟨j, some i⟩, u, v =>
      if u = 0 ∧ v = 0 then auxVar j i else if u = 1 ∧ v = 1 then coneTop K j
      else coneCoord K j i

/-- The block-diagonal affine map of the semidefinite formulation. -/
def socMap (s : Fin q → V →ᵃ[ℝ] ℝ) (K : ∀ j, V →ᵃ[ℝ] (Fin (m j) → ℝ) × ℝ) :
    V × Aux m →ᵃ[ℝ] Matrix (Σ b : SocIdx (q := q) m, Fin (socOrder m b))
      (Σ b : SocIdx (q := q) m, Fin (socOrder m b)) ℝ where
  toFun z := Matrix.of fun row col =>
    if row.1 = col.1 then socEntry s K row.1 row.2 col.2 z else 0
  linear :=
    { toFun := fun v => Matrix.of fun row col =>
        if row.1 = col.1 then (socEntry s K row.1 row.2 col.2).linear v else 0
      map_add' := fun v w => by
        ext row col
        simp only [Matrix.of_apply, Matrix.add_apply, map_add]
        split_ifs <;> simp
      map_smul' := fun c v => by
        ext row col
        simp only [Matrix.of_apply, Matrix.smul_apply, map_smul, RingHom.id_apply]
        split_ifs <;> simp }
  map_vadd' := fun p v => by
    ext row col
    simp only [Matrix.of_apply, vadd_eq_add, Matrix.add_apply, LinearMap.coe_mk, AddHom.coe_mk]
    split_ifs
    · exact (socEntry s K _ _ _).map_vadd p v
    · simp

lemma socMap_apply (s : Fin q → V →ᵃ[ℝ] ℝ) (K : ∀ j, V →ᵃ[ℝ] (Fin (m j) → ℝ) × ℝ)
    (z : V × Aux m) (row col : Σ b : SocIdx (q := q) m, Fin (socOrder m b)) :
    socMap s K z row col = if row.1 = col.1 then socEntry s K row.1 row.2 col.2 z else 0 := rfl

lemma socMap_blockDiag (s : Fin q → V →ᵃ[ℝ] ℝ) (K : ∀ j, V →ᵃ[ℝ] (Fin (m j) → ℝ) × ℝ)
    (z : V × Aux m) : BlockDiag (socMap s K z) := fun a b hab => by
  simp [socMap_apply, hab]

lemma blk_socMap (s : Fin q → V →ᵃ[ℝ] ℝ) (K : ∀ j, V →ᵃ[ℝ] (Fin (m j) → ℝ) × ℝ)
    (z : V × Aux m) (b : SocIdx (q := q) m) (u v : Fin (socOrder m b)) :
    blk (socMap s K z) b u v = socEntry s K b u v z := by
  simp [blk, socMap_apply]

/-- The semidefinite condition on the blocks is the second-order cone condition with the
added variables. -/
lemma socMap_psd_iff (s : Fin q → V →ᵃ[ℝ] ℝ) (K : ∀ j, V →ᵃ[ℝ] (Fin (m j) → ℝ) × ℝ)
    (z : V × Aux m) : (socMap s K z).PosSemidef ↔
      (∀ i, 0 ≤ s i z.1) ∧ ∀ j, ∑ i, z.2 ⟨j, i⟩ ≤ (K j z.1).2 ∧
        ∀ i, 0 ≤ z.2 ⟨j, i⟩ ∧ 0 ≤ (K j z.1).2 ∧ (K j z.1).1 i ^ 2 ≤ z.2 ⟨j, i⟩ * (K j z.1).2 := by
  have hblk : ∀ b, (blk (socMap s K z) b).PosSemidef ↔ match b with
      | Sum.inl i => 0 ≤ s i z.1
      | Sum.inr ⟨j, none⟩ => ∑ i, z.2 ⟨j, i⟩ ≤ (K j z.1).2
      | Sum.inr ⟨j, some i⟩ => 0 ≤ z.2 ⟨j, i⟩ ∧ 0 ≤ (K j z.1).2 ∧
          (K j z.1).1 i ^ 2 ≤ z.2 ⟨j, i⟩ * (K j z.1).2 := by
    rintro (i | ⟨j, _ | i⟩)
    · have he : (blk (socMap s K z) (Sum.inl i) : Matrix (Fin 1) (Fin 1) ℝ) = !![s i z.1] := by
        ext u v
        rw [blk_socMap]
        fin_cases u; fin_cases v
        simp [socEntry]
        rfl
      exact (Iff.of_eq (congrArg Matrix.PosSemidef he)).trans ((posSemidef_one_iff _).trans Iff.rfl)
    · have he : (blk (socMap s K z) (Sum.inr ⟨j, none⟩) : Matrix (Fin 1) (Fin 1) ℝ) =
          !![(K j z.1).2 - ∑ i, z.2 ⟨j, i⟩] := by
        ext u v
        rw [blk_socMap]
        fin_cases u; fin_cases v
        simp [socEntry, coneTop, auxSum_apply]
        rfl
      exact (Iff.of_eq (congrArg Matrix.PosSemidef he)).trans ((posSemidef_one_iff _).trans sub_nonneg)
    · have he : (blk (socMap s K z) (Sum.inr ⟨j, some i⟩) : Matrix (Fin 2) (Fin 2) ℝ) =
          !![z.2 ⟨j, i⟩, (K j z.1).1 i; (K j z.1).1 i, (K j z.1).2] := by
        ext u v
        rw [blk_socMap]
        fin_cases u <;> fin_cases v <;>
          simp [socEntry, coneTop, coneCoord, auxVar] <;> rfl
      refine (Iff.of_eq (congrArg Matrix.PosSemidef he)).trans ?_
      exact posSemidef_two_iff _ _ _
  constructor
  · intro h
    exact ⟨fun i => (hblk (Sum.inl i)).1 (blk_posSemidef h _), fun j =>
      ⟨(hblk (Sum.inr ⟨j, none⟩)).1 (blk_posSemidef h _),
        fun i => (hblk (Sum.inr ⟨j, some i⟩)).1 (blk_posSemidef h _)⟩⟩
  · rintro ⟨h1, h2⟩
    refine posSemidef_of_blocks (socMap_blockDiag s K z) ?_
    rintro (i | ⟨j, _ | i⟩)
    · exact (hblk (Sum.inl i)).2 (h1 i)
    · exact (hblk (Sum.inr ⟨j, none⟩)).2 (h2 j).1
    · exact (hblk (Sum.inr ⟨j, some i⟩)).2 ((h2 j).2 i)

/-- The point with the added variables `a_{j,i} = x_i^2 / z`. -/
def socPoint (K : ∀ j, V →ᵃ[ℝ] (Fin (m j) → ℝ) × ℝ) (x : V) : V × Aux m :=
  (x, fun b => (K b.1 x).1 b.2 ^ 2 / (K b.1 x).2)

/-- **The passage to block-diagonal formulations.** A second-order cone formulation gives a
block-diagonal semidefinite formulation of the same problem with the added variables. -/
theorem soc_blocks {τ : ℝ} {val : Inst → Sol → ℝ} {Cg Sd : Inst → ℝ} {L : AffineSubspace ℝ V}
    {s : Fin q → V →ᵃ[ℝ] ℝ} {K : ∀ j, V →ᵃ[ℝ] (Fin (m j) → ℝ) × ℝ} {p : Sol → V}
    {wf : Inst → V →ᵃ[ℝ] ℝ} (h : IsSOCFormulationOf τ val Cg Sd L s K p wf) :
    (∀ z ∈ L.comap AffineMap.fst, BlockDiag (socMap s K z)) ∧
      IsSDPFormulationOf τ val Cg Sd (L.comap AffineMap.fst) (socMap s K)
        (fun a => socPoint K (p a)) (fun f => (wf f).comp AffineMap.fst) := by
  obtain ⟨hp, hv⟩ := h
  have region : ∀ z ∈ spectrahedron (L.comap AffineMap.fst) (socMap s K),
      z.1 ∈ socRegion L s K := by
    rintro z ⟨hzL, hzP⟩
    obtain ⟨h1, h2⟩ := (socMap_psd_iff s K z).1 hzP
    exact ⟨hzL, h1, fun j => lorentz_of_blocks _ _ _ (h2 j).1 (h2 j).2⟩
  refine ⟨fun z _ => socMap_blockDiag s K z, ?_, fun f hf => ?_⟩
  · intro a
    obtain ⟨hL, hs, hK⟩ := hp a
    refine ⟨hL, (socMap_psd_iff s K _).2 ⟨hs, fun j => ?_⟩⟩
    exact blocks_of_lorentz (hK j)
  · obtain ⟨hval, hle⟩ := hv f hf
    exact ⟨fun a => hval a, fun z hz => hle z.1 (region z hz)⟩

lemma socOrder_sum : ∑ b, ((socOrder (q := q) m b : ℕ) : ℝ)^2 = q + ∑ j, (1 + 4 * (m j : ℝ)) := by
  rw [Fintype.sum_sum_type, Fintype.sum_sigma]
  simp [socOrder, Fintype.sum_option]
  ring_nf

end Formulations

/-- **Second-order cone formulations.** Under the hypotheses of Theorem 4.2, every
second-order cone formulation with guarantees `(C, S)`, with `q` linear inequalities and
Lorentz cones of total dimension `D = ∑ (m_j + 1)`, satisfies
`δ exp(c d (δ/k)^{3/2}) ≤ C (1 + q + 4 D)`. -/
theorem socp_solutions :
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
        ∀ {V : Type} [AddCommGroup V] [Module ℝ V] {q t : ℕ} (m : Fin t → ℕ)
          (L : AffineSubspace ℝ V) (s : Fin q → V →ᵃ[ℝ] ℝ)
          (K : ∀ j, V →ᵃ[ℝ] (Fin (m j) → ℝ) × ℝ) (p : Sol → V) (wf : Inst → V →ᵃ[ℝ] ℝ),
          IsSOCFormulationOf τ val Cg Sd L s K p wf →
          δ * exp (c * d * (δ/k)^(3/2:ℝ)) ≤ C * (1 + q + 4 * ∑ j, ((m j : ℝ) + 1)) := by
  obtain ⟨c, C, hc, hC, H⟩ := block_solutions
  refine ⟨c, C, hc, hC, ?_⟩
  intro Inst Sol I X Y J _ _ _ _ _ _ _ τ hτ val Cg Sd φ ψ d k hφ hψ hk1 hkd f w ρ σ b h U osc δ
    hf hρ hσ hr hU ho hsum he h1 hδ hδ1 hneg V _ _ q t m L s K p wf hform
  obtain ⟨hblock, hsdp⟩ := soc_blocks hform
  have hb := H τ hτ val Cg Sd φ ψ d k hφ hψ hk1 hkd f w ρ σ b h U osc δ hf hρ hσ hr hU ho hsum
    he h1 hδ hδ1 hneg (socOrder (q := q) m) _ (socMap s K) _ _ hblock hsdp
  rw [socOrder_sum] at hb
  refine hb.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  have : ∑ j, (1 + 4 * (m j : ℝ)) ≤ 4 * ∑ j, ((m j : ℝ) + 1) := by
    rw [mul_sum]; exact sum_le_sum fun j _ => by linarith
  linarith

end Method
