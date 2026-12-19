module

public import Lemmata.WlPolynomialFactoring.Statement

@[expose] public section

namespace Lemmata.WlPolynomialFactoring

open scoped BigOperators
open Polynomial

/-!
## Helper Lemmas on Relations and 2D-WL Invariants
-/

@[simp]
lemma mem_relTranspose {X : Type*} {r : Set (X × X)} {x y : X} :
    (x, y) ∈ relTranspose r ↔ (y, x) ∈ r := Iff.rfl

@[simp]
lemma relTranspose_relTranspose {X : Type*} (r : Set (X × X)) :
    relTranspose (relTranspose r) = r := by
  ext ⟨x, y⟩; rfl

@[simp]
lemma relTranspose_diag {X : Type*} : relTranspose (relDiag X) = relDiag X := by
  ext ⟨x, y⟩; exact eq_comm

@[simp]
lemma mem_relDiag {X : Type*} {x y : X} : (x, y) ∈ relDiag X ↔ x = y := Iff.rfl

lemma MatrixInvariant.mul {X : Type*} [Fintype X] {σ : Equiv.Perm X} {A B : Matrix X X ℕ}
    (hA : MatrixInvariant σ A) (hB : MatrixInvariant σ B) :
    MatrixInvariant σ (A * B) := by
  intro i j
  simp only [Matrix.mul_apply]
  refine (Fintype.sum_equiv σ _ _ fun k => ?_).symm
  rw [hA i k, hB k j]

lemma MatrixInvariant.levelMatrix {X : Type*} {σ : Equiv.Perm X} {M : Matrix X X ℕ}
    (hM : MatrixInvariant σ M) (l : ℕ) :
    MatrixInvariant σ (levelMatrix M l) := by
  intro i j
  simp only [WlPolynomialFactoring.levelMatrix, Matrix.of_apply, hM i j]

lemma RelInvariant.inter {X : Type*} {σ : Equiv.Perm X} {r s : Set (X × X)}
    (hr : RelInvariant σ r) (hs : RelInvariant σ s) :
    RelInvariant σ (r ∩ s) := fun i j => and_congr (hr i j) (hs i j)

lemma RelInvariant.sdiff {X : Type*} {σ : Equiv.Perm X} {r s : Set (X × X)}
    (hr : RelInvariant σ r) (hs : RelInvariant σ s) :
    RelInvariant σ (r \ s) := fun i j => and_congr (hr i j) (not_congr (hs i j))

lemma levelMatrix_mul_transpose {X : Type*} [Fintype X] (A B : Matrix X X ℕ) (l : ℕ) :
    (levelMatrix (A * B) l).transpose = levelMatrix (B.transpose * A.transpose) l := by
  ext i j
  simp only [Matrix.transpose_apply, levelMatrix, Matrix.of_apply, ← Matrix.transpose_mul]

/-!
## Association Scheme Lemmas
-/

section SchemeProofs

variable {X : Type*} [Fintype X] [DecidableEq X] (A : AssociationScheme X)

lemma AssociationScheme.existsUnique_color (x y : X) :
    ∃! s, s ∈ A.colors ∧ (x, y) ∈ s := by
  obtain ⟨s, hs, hxy⟩ := A.cover x y
  refine ⟨s, ⟨hs, hxy⟩, ?_⟩
  rintro t ⟨ht, hxy'⟩
  by_contra hne
  exact Set.disjoint_left.mp (A.pairwiseDisjoint t ht s hs hne) hxy' hxy

/-- Every color `s` in an association scheme has constant out-degree `a_{s, s*, I}`. -/
lemma AssociationScheme.outDegree_eq_interNum {s : Set (X × X)} (hs : s ∈ A.colors) (x : X) :
    Set.ncard {y : X | (x, y) ∈ s} =
      A.interNum s (relTranspose s) (relDiag X) := by
  have h := A.interNum_spec s hs (relTranspose s) (A.transpose_mem s hs) (relDiag X) A.diag_mem
    x x rfl
  convert h using 2
  ext y
  simp [mem_relTranspose]

lemma AssociationScheme.mem_subsetMul {R T : Finset (Set (X × X))} {r : Set (X × X)}
    (hR : R ⊆ A.colors) (hT : T ⊆ A.colors) (hr : r ∈ A.colors) :
    r ∈ A.subsetMul R T ↔
      ∃ p ∈ R, ∃ q ∈ T, ∃ x y z : X, (x, y) ∈ p ∧ (y, z) ∈ q ∧ (x, z) ∈ r := by
  classical
  simp only [AssociationScheme.subsetMul, Finset.mem_filter, hr, true_and]
  constructor
  · rintro ⟨p, hp, q, hq, hne⟩
    obtain ⟨⟨x, z⟩, hxz⟩ := A.nonempty_color r hr
    have hcard := A.interNum_spec p (hR hp) q (hT hq) r hr x z hxz
    have hpos : 0 < Set.ncard {y : X | (x, y) ∈ p ∧ (y, z) ∈ q} := by
      rw [hcard]; exact Nat.pos_of_ne_zero hne
    obtain ⟨y, hy1, hy2⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
    exact ⟨p, hp, q, hq, x, y, z, hy1, hy2, hxz⟩
  · rintro ⟨p, hp, q, hq, x, y, z, hxy, hyz, hxz⟩
    refine ⟨p, hp, q, hq, ?_⟩
    have hcard := A.interNum_spec p (hR hp) q (hT hq) r hr x z hxz
    rw [← hcard]
    exact ((Set.ncard_pos (s := {y : X | (x, y) ∈ p ∧ (y, z) ∈ q}) (Set.toFinite _)).mpr
      ⟨y, hxy, hyz⟩).ne'

omit [Fintype X] [DecidableEq X] in
lemma mem_subsetTranspose {R : Finset (Set (X × X))} {s : Set (X × X)} :
    s ∈ subsetTranspose R ↔ relTranspose s ∈ R := by
  classical
  simp only [subsetTranspose, Finset.mem_image]
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa using ht
  · intro h
    exact ⟨relTranspose s, h, relTranspose_relTranspose s⟩

lemma AssociationScheme.subsetTranspose_subset_colors {R : Finset (Set (X × X))}
    (hR : R ⊆ A.colors) : subsetTranspose R ⊆ A.colors := by
  intro s hs
  rw [mem_subsetTranspose] at hs
  have := A.transpose_mem (relTranspose s) (hR hs)
  simpa using this

lemma AssociationScheme.IsClosedSubset.diag_mem {A : AssociationScheme X}
    {R : Finset (Set (X × X))} (hR : A.IsClosedSubset R) : relDiag X ∈ R := by
  obtain ⟨s, hs⟩ := hR.nonempty
  obtain ⟨⟨x, y⟩, hxy⟩ := A.nonempty_color s (hR.subset_colors hs)
  apply hR.mul_closed
  rw [A.mem_subsetMul (A.subsetTranspose_subset_colors hR.subset_colors) hR.subset_colors A.diag_mem]
  refine ⟨relTranspose s, ?_, s, hs, y, x, y, hxy, hxy, rfl⟩
  rw [mem_subsetTranspose]; simpa using hs

lemma AssociationScheme.IsClosedSubset.transpose_mem {A : AssociationScheme X}
    {R : Finset (Set (X × X))} (hR : A.IsClosedSubset R)
    {s : Set (X × X)} (hs : s ∈ R) : relTranspose s ∈ R := by
  have hs' : relTranspose s ∈ A.colors := A.transpose_mem s (hR.subset_colors hs)
  obtain ⟨⟨x, y⟩, hxy⟩ := A.nonempty_color s (hR.subset_colors hs)
  apply hR.mul_closed
  rw [A.mem_subsetMul (A.subsetTranspose_subset_colors hR.subset_colors) hR.subset_colors hs']
  refine ⟨relTranspose s, ?_, relDiag X, hR.diag_mem, y, x, x, hxy, rfl, hxy⟩
  rw [mem_subsetTranspose]; simpa using hs

lemma AssociationScheme.IsClosedSubset.subsetTranspose_eq {A : AssociationScheme X}
    {R : Finset (Set (X × X))} (hR : A.IsClosedSubset R) :
    subsetTranspose R = R := by
  ext s
  rw [mem_subsetTranspose]
  constructor
  · intro h
    have h' := hR.transpose_mem h
    rwa [relTranspose_relTranspose] at h'
  · intro h
    exact hR.transpose_mem h

lemma AssociationScheme.subsetMul_mono {R₁ R₂ T₁ T₂ : Finset (Set (X × X))}
    (hR : R₁ ⊆ R₂) (hT : T₁ ⊆ T₂) :
    A.subsetMul R₁ T₁ ⊆ A.subsetMul R₂ T₂ := by
  classical
  intro r hr
  simp only [AssociationScheme.subsetMul, Finset.mem_filter] at hr ⊢
  obtain ⟨hr_col, p, hp, q, hq, hne⟩ := hr
  exact ⟨hr_col, p, hR hp, q, hT hq, hne⟩

lemma AssociationScheme.subset_closedClosure {R : Finset (Set (X × X))} (hR : R ⊆ A.colors) :
    R ⊆ A.closedClosure R := by
  classical
  intro s hs
  exact Finset.mem_filter.mpr ⟨hR hs, fun _ _ hRT => hRT hs⟩

lemma AssociationScheme.isClosedSubset_closedClosure {R : Finset (Set (X × X))}
    (_hR : R ⊆ A.colors) : A.IsClosedSubset (A.closedClosure R) := by
  classical
  refine ⟨Finset.filter_subset _ _, ⟨relDiag X, Finset.mem_filter.mpr
    ⟨A.diag_mem, fun _ hT _ => hT.diag_mem⟩⟩, ?_⟩
  intro r hr
  have hr_col : r ∈ A.colors := (Finset.mem_filter.mp hr).1
  refine Finset.mem_filter.mpr ⟨hr_col, fun T hT hRT => ?_⟩
  have hclT : A.closedClosure R ⊆ T := fun s hs => (Finset.mem_filter.mp hs).2 T hT hRT
  have htrT : subsetTranspose (A.closedClosure R) ⊆ subsetTranspose T := by
    intro s hs
    rw [mem_subsetTranspose] at hs ⊢
    exact hclT hs
  exact hT.mul_closed (A.subsetMul_mono htrT hclT hr)

/-- Every block `xR` of a color subset `R ⊆ A.colors` has size `A.valency R`. -/
lemma AssociationScheme.card_relNeighborhood {R : Finset (Set (X × X))} (hsub : R ⊆ A.colors)
    (x : X) : Set.ncard (relNeighborhood R x) = A.valency R := by
  classical
  have hconv : ∀ S : Set X, Set.ncard S = (Finset.univ.filter (· ∈ S)).card := fun S => by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext y
    simp
  rw [hconv]
  have hbiUnion :
      (Finset.univ.filter fun y : X => y ∈ relNeighborhood R x) =
        R.biUnion fun s => Finset.univ.filter fun y : X => (x, y) ∈ s := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    rfl
  rw [hbiUnion, Finset.card_biUnion]
  · unfold AssociationScheme.valency
    refine Finset.sum_congr rfl fun s hs => ?_
    have hcard_s : (Finset.univ.filter fun y : X => (x, y) ∈ s).card =
        Set.ncard {y : X | (x, y) ∈ s} := by
      rw [hconv {y : X | (x, y) ∈ s}]
      rfl
    rw [hcard_s]
    exact A.outDegree_eq_interNum (hsub hs) x
  · intro s hs t ht hst
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro y hys hyt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hys hyt
    exact Set.disjoint_left.mp (A.pairwiseDisjoint s (hsub hs) t (hsub ht) hst) hys hyt

end SchemeProofs

/-!
## Schurian Schemes and Appendix A (Lemma `primitiveperm`)
-/

section Schurian

variable {G X : Type*} [Group G] [Fintype X] [DecidableEq X] [MulAction G X]

omit [Fintype X] [DecidableEq X] in
lemma mem_twoOrbit_self (x y : X) : (x, y) ∈ twoOrbit G x y :=
  ⟨1, one_smul G x, one_smul G y⟩

omit [Fintype X] [DecidableEq X] in
lemma twoOrbit_eq_of_mem {x y u v : X} (h : (u, v) ∈ twoOrbit G x y) :
    twoOrbit G u v = twoOrbit G x y := by
  obtain ⟨g, rfl, rfl⟩ := h
  ext ⟨a, b⟩
  constructor
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨h * g, mul_smul h g x, mul_smul h g y⟩
  · rintro ⟨h, rfl, rfl⟩
    exact ⟨h * g⁻¹, by rw [mul_smul, inv_smul_smul], by rw [mul_smul, inv_smul_smul]⟩

omit [Fintype X] [DecidableEq X] in
lemma relTranspose_twoOrbit (x y : X) :
    relTranspose (twoOrbit G x y) = twoOrbit G y x := by
  ext ⟨a, b⟩
  simp only [mem_relTranspose, twoOrbit, Set.mem_ofPred_eq]
  exact ⟨fun ⟨g, h1, h2⟩ => ⟨g, h2, h1⟩, fun ⟨g, h1, h2⟩ => ⟨g, h2, h1⟩⟩

omit [Fintype X] [DecidableEq X] in
lemma twoOrbit_diag_eq (htrans : MulAction.IsPretransitive G X) (x : X) :
    twoOrbit G x x = relDiag X := by
  ext ⟨a, b⟩
  simp only [twoOrbit, Set.mem_ofPred_eq, mem_relDiag]
  constructor
  · rintro ⟨g, rfl, rfl⟩; rfl
  · rintro rfl
    obtain ⟨g, hg⟩ := htrans.exists_smul_eq x a
    exact ⟨g, hg, hg⟩

/-- The Schurian association scheme `(X, G//X)` of a transitive group action. -/
noncomputable def schurianScheme (hX : Nonempty X) (htrans : MulAction.IsPretransitive G X) :
    AssociationScheme X := by
  classical
  let colors : Finset (Set (X × X)) :=
    (Finset.univ ×ˢ Finset.univ).image fun p : X × X => twoOrbit G p.1 p.2
  refine
    { colors := colors
      nonempty_X := hX
      nonempty_color := ?_
      pairwiseDisjoint := ?_
      cover := ?_
      transpose_mem := ?_
      diag_mem := ?_
      interNum := fun p q r =>
        if h : r.Nonempty then
          Set.ncard {y : X | (h.some.1, y) ∈ p ∧ (y, h.some.2) ∈ q}
        else 0
      interNum_spec := ?_ }
  · intro s hs
    simp only [colors, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and] at hs
    obtain ⟨⟨x, y⟩, rfl⟩ := hs
    exact ⟨(x, y), mem_twoOrbit_self x y⟩
  · intro s hs t ht hne
    rw [Set.disjoint_left]
    intro ⟨a, b⟩ hab_s hab_t
    simp only [colors, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and] at hs ht
    obtain ⟨⟨x, y⟩, rfl⟩ := hs
    obtain ⟨⟨u, v⟩, rfl⟩ := ht
    exact hne ((twoOrbit_eq_of_mem hab_s).symm.trans (twoOrbit_eq_of_mem hab_t))
  · intro x y
    refine ⟨twoOrbit G x y, ?_, mem_twoOrbit_self x y⟩
    simp only [colors, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨(x, y), rfl⟩
  · intro s hs
    simp only [colors, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and] at hs ⊢
    obtain ⟨⟨x, y⟩, rfl⟩ := hs
    exact ⟨(y, x), (relTranspose_twoOrbit x y).symm⟩
  · obtain ⟨x⟩ := hX
    simp only [colors, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and]
    exact ⟨(x, x), twoOrbit_diag_eq htrans x⟩
  · intro p hp q hq r hr x z hxz
    have hne : r.Nonempty := ⟨(x, z), hxz⟩
    rw [dite_eq_left hne]
    simp only [colors, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and] at hp hq hr
    obtain ⟨⟨px, py⟩, rfl⟩ := hp
    obtain ⟨⟨qx, qy⟩, rfl⟩ := hq
    obtain ⟨⟨rx, ry⟩, rfl⟩ := hr
    have h1 : (hne.some.1, hne.some.2) ∈ twoOrbit G x z := by
      rw [twoOrbit_eq_of_mem hxz]
      exact hne.some_mem
    obtain ⟨g, hg1, hg2⟩ := h1
    have hconv : ∀ S : Set X, Set.ncard S = (Finset.univ.filter (· ∈ S)).card := fun S => by
      rw [← Set.ncard_coe_finset]
      congr 1
      ext y
      simp
    rw [hconv, hconv]
    refine Finset.card_bij (fun y _ => g • y) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      obtain ⟨⟨g₁, h1a, h1b⟩, ⟨g₂, h2a, h2b⟩⟩ := hy
      refine ⟨⟨g * g₁, ?_, ?_⟩, ⟨g * g₂, ?_, ?_⟩⟩
      · rw [mul_smul, h1a, hg1]
      · rw [mul_smul, h1b]
      · rw [mul_smul, h2a]
      · rw [mul_smul, h2b, hg2]
    · intro y₁ _ y₂ _ h
      exact (MulAction.bijective g).1 h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine ⟨g⁻¹ • w, ?_, smul_inv_smul g w⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨⟨g₁, h1a, h1b⟩, ⟨g₂, h2a, h2b⟩⟩ := hw
      refine ⟨⟨g⁻¹ * g₁, ?_, ?_⟩, ⟨g⁻¹ * g₂, ?_, ?_⟩⟩
      · rw [mul_smul, h1a, ← hg1, inv_smul_smul]
      · rw [mul_smul, h1b]
      · rw [mul_smul, h2a]
      · rw [mul_smul, h2b, ← hg2, inv_smul_smul]

end Schurian

/-!
## Polynomial Helper Lemma
-/

lemma rootMultiplicity_finset_prod {F : Type*} [Field F] {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Polynomial F) (a : F) (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).rootMultiplicity a = ∑ i ∈ s, (f i).rootMultiplicity a := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi : f i ≠ 0 := hf i (Finset.mem_insert_self i s)
    have hfs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hprod : ∏ j ∈ s, f j ≠ 0 := Finset.prod_ne_zero_iff.mpr hfs
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      Polynomial.rootMultiplicity_mul (mul_ne_zero hfi hprod), ih hfs]

-- DOCS_BEGIN_MAIN
/-- **Zero-divisor leading-coefficient criterion (Ch. 2.3 & 3.1)**:
if a nonzero polynomial in `(Fin n → F)[y]` has two components with distinct degrees,
its leading coefficient is a non-trivial zero divisor. -/
theorem leadingCoeff_zero_divisor_of_deg_ne : LeadingCoeffZeroDivisorProp := by
  intro F _ n P i j hP hdeg
  have hle : ∀ k : Fin n, (polyComponent P k).natDegree ≤ P.natDegree := fun _ =>
    Polynomial.natDegree_map_le
  have hne_top : ∃ b : Fin n, P.leadingCoeff b ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hP (Polynomial.leadingCoeff_eq_zero.mp (funext hall))
  obtain ⟨b, hb⟩ := hne_top
  have hlt : (polyComponent P i).natDegree < P.natDegree ∨
      (polyComponent P j).natDegree < P.natDegree := by
    by_contra h
    push Not at h
    exact hdeg ((le_antisymm (hle i) h.1).trans (le_antisymm (hle j) h.2).symm)
  rcases hlt with hi | hj
  · refine ⟨i, b, ?_, hb⟩
    have hcoeff : (polyComponent P i).coeff P.natDegree = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hi
    rw [polyComponent, Polynomial.coeff_map, Pi.evalRingHom_apply] at hcoeff
    exact hcoeff
  · refine ⟨j, b, ?_, hb⟩
    have hcoeff : (polyComponent P j).coeff P.natDegree = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt hj
    rw [polyComponent, Polynomial.coeff_map, Pi.evalRingHom_apply] at hcoeff
    exact hcoeff

/-- **Transpose closure of 2-Sylow colors (Ch. 3.1, Lemma `transpose`)**:
for odd `w`, the transpose of `twoSylowRel ξ w c` is `twoSylowRel ξ w (-c)`. -/
theorem relTranspose_twoSylowRel : TwoSylowTransposeProp := by
  intro F _ n ξ w hw c
  ext ⟨i, j⟩
  simp only [mem_relTranspose, twoSylowRel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hji, hpow⟩
    refine ⟨Ne.symm hji, ?_⟩
    have hneg : (ξ i - ξ j) ^ w = -((ξ j - ξ i) ^ w) := by
      rw [← neg_sub (ξ j) (ξ i), hw.neg_pow]
    rw [hneg, hpow]
  · rintro ⟨hij, hpow⟩
    refine ⟨Ne.symm hij, ?_⟩
    have hneg : (ξ j - ξ i) ^ w = -((ξ i - ξ j) ^ w) := by
      rw [← neg_sub (ξ i) (ξ j), hw.neg_pow]
    rw [hneg, hpow, neg_neg]

/-- **Root multiplicity theorem for polynomial matrix multiplication (Ch. 3.2)**:
for distinct roots `ξ` and relations `S₁, S₂`, the multiplicity of `ξ j - ξ k` as a root of
`mulColorPolyComp ξ S₁ S₂ j` equals `(adjMatrix S₁ * adjMatrix S₂) j k`. -/
theorem rootMultiplicity_mulColorPolyComp : RootMultiplicityMulProp := by
  intro F _ _ n ξ S₁ S₂ _ _ j k
  unfold mulColorPolyComp
  rw [rootMultiplicity_finset_prod]
  · simp only [Matrix.mul_apply, adjMatrix, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [rootMultiplicity_finset_prod]
    · have hinner : ∀ k' : Fin n,
          (X - C (ξ j - ξ k')).rootMultiplicity (ξ j - ξ k) = if k' = k then 1 else 0 := by
        intro k'
        rw [Polynomial.rootMultiplicity_X_sub_C]
        by_cases hk : k' = k
        · subst hk; simp
        · have hne : ξ j - ξ k ≠ ξ j - ξ k' := fun h => hk (ξ.injective (sub_right_inj.mp h)).symm
          simp [hne, hk]
      simp only [hinner, Finset.sum_ite_eq', Finset.mem_filter, Finset.mem_univ, true_and]
    · exact fun k' _ => Polynomial.X_sub_C_ne_zero _
  · exact fun i _ => Finset.prod_ne_zero_iff.mpr fun k' _ => Polynomial.X_sub_C_ne_zero _

/-- **Closed subsets and partitions (Ch. 3.3, Lemma `partition`)**:
a non-empty subset `R ⊆ A.colors` is closed iff `y ∈ xR` is an equivalence relation on `X`. -/
theorem isClosedSubset_iff_equivalence : ClosedSubsetPartitionProp := by
  intro X _ _ A R hsub hne
  constructor
  · intro hR
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact ⟨relDiag X, hR.diag_mem, rfl⟩
    · rintro x y ⟨s, hs, hxy⟩
      exact ⟨relTranspose s, hR.transpose_mem hs, hxy⟩
    · rintro x y z ⟨p, hp, hxy⟩ ⟨q, hq, hyz⟩
      obtain ⟨r, hr, hxz⟩ := A.cover x z
      refine ⟨r, ?_, hxz⟩
      apply hR.mul_closed
      rw [A.mem_subsetMul (A.subsetTranspose_subset_colors hsub) hsub hr]
      refine ⟨p, ?_, q, hq, x, y, z, hxy, hyz, hxz⟩
      rw [hR.subsetTranspose_eq]
      exact hp
  · intro heq
    refine ⟨hsub, hne, ?_⟩
    intro r hr
    have hr_col : r ∈ A.colors := by
      classical
      exact (Finset.mem_filter.mp hr).1
    rw [A.mem_subsetMul (A.subsetTranspose_subset_colors hsub) hsub hr_col] at hr
    obtain ⟨p, hp, q, hq, x, y, z, hxy, hyz, hxz⟩ := hr
    rw [mem_subsetTranspose] at hp
    have hyx : x ∈ relNeighborhood R y := ⟨relTranspose p, hp, hxy⟩
    have hxy' : y ∈ relNeighborhood R x := heq.symm hyx
    have hyz' : z ∈ relNeighborhood R y := ⟨q, hq, hyz⟩
    obtain ⟨r', hr', hxz'⟩ := heq.trans hxy' hyz'
    have huniq := (A.existsUnique_color x z).unique ⟨hr_col, hxz⟩ ⟨hsub hr', hxz'⟩
    exact huniq ▸ hr'

/-- **Primitivity criterion (Ch. 3.3, Theorem `primitive`)**:
an association scheme is primitive iff every non-identity color generates `A.colors`. -/
theorem isPrimitive_iff_singleton_closure : PrimitiveSingletonClosureProp := by
  classical
  intro X _ _ A
  constructor
  · intro hprim s hs hne
    have hcl := A.isClosedSubset_closedClosure (Finset.singleton_subset_iff.mpr hs)
    rcases hprim _ hcl with h1 | h2
    · exfalso
      have : s ∈ ({relDiag X} : Finset (Set (X × X))) :=
        h1 ▸ A.subset_closedClosure (Finset.singleton_subset_iff.mpr hs)
          (Finset.mem_singleton_self s)
      exact hne (Finset.mem_singleton.mp this)
    · exact h2
  · intro hgen R hR
    by_cases h1 : R = {relDiag X}
    · exact Or.inl h1
    · right
      have hex : ∃ s ∈ R, s ≠ relDiag X := by
        by_contra hall
        push Not at hall
        apply h1
        ext s
        simp only [Finset.mem_singleton]
        exact ⟨hall s, fun hs => hs ▸ hR.diag_mem⟩
      obtain ⟨s, hsR, hsne⟩ := hex
      have hcl_sub : A.closedClosure {s} ⊆ R := by
        intro t ht
        exact (Finset.mem_filter.mp ht).2 R hR (Finset.singleton_subset_iff.mpr hsR)
      rw [hgen s (hR.subset_colors hsR) hsne] at hcl_sub
      exact Finset.Subset.antisymm hR.subset_colors hcl_sub

/-- **Schurian scheme primitivity (Appendix A, Lemma `primitiveperm`)**:
the Schurian association scheme of a transitive action of `G` on `X` is primitive iff every
`G`-invariant equivalence relation on `X` is trivial. -/
theorem schurianScheme_isPrimitive_iff {G X : Type} [Group G] [Fintype X] [DecidableEq X]
    [MulAction G X] (hX : Nonempty X) (htrans : MulAction.IsPretransitive G X) :
    (schurianScheme (G := G) hX htrans).IsPrimitive ↔
      ∀ (r : X → X → Prop), Equivalence r →
        (∀ g : G, ∀ x y : X, r (g • x) (g • y) ↔ r x y) →
        (∀ x y, r x y ↔ x = y) ∨ (∀ x y, r x y) := by
  classical
  let A := schurianScheme (G := G) hX htrans
  constructor
  · intro hprim r heq hinv
    let R : Finset (Set (X × X)) := A.colors.filter fun s => ∃ x y, (x, y) ∈ s ∧ r x y
    have hRsub : R ⊆ A.colors := Finset.filter_subset _ _
    have hRne : R.Nonempty := by
      obtain ⟨x⟩ := hX
      exact ⟨relDiag X, Finset.mem_filter.mpr ⟨A.diag_mem, x, x, rfl, heq.refl x⟩⟩
    have hmem_iff : ∀ x y : X, y ∈ relNeighborhood R x ↔ r x y := by
      intro x y
      constructor
      · rintro ⟨s, hsR, hxy⟩
        obtain ⟨hs_col, u, v, huv, hruv⟩ := Finset.mem_filter.mp hsR
        simp only [A, schurianScheme, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
          true_and] at hs_col
        obtain ⟨⟨a, b⟩, rfl⟩ := hs_col
        have hxy' : (x, y) ∈ twoOrbit G u v := by
          rw [twoOrbit_eq_of_mem huv]
          exact hxy
        obtain ⟨g, rfl, rfl⟩ := hxy'
        exact (hinv g u v).mpr hruv
      · intro hrxy
        refine ⟨twoOrbit G x y, ?_, mem_twoOrbit_self x y⟩
        refine Finset.mem_filter.mpr ⟨?_, x, y, mem_twoOrbit_self x y, hrxy⟩
        simp only [A, schurianScheme, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
          true_and]
        exact ⟨(x, y), rfl⟩
    have hclosed : A.IsClosedSubset R := by
      rw [isClosedSubset_iff_equivalence A hRsub hRne]
      exact ⟨fun x => (hmem_iff x x).mpr (heq.refl x),
        fun {_ _} h => (hmem_iff _ _).mpr (heq.symm ((hmem_iff _ _).mp h)),
        fun {_ _ _} h1 h2 =>
          (hmem_iff _ _).mpr (heq.trans ((hmem_iff _ _).mp h1) ((hmem_iff _ _).mp h2))⟩
    rcases hprim R hclosed with h1 | h2
    · left
      intro x y
      rw [← hmem_iff x y, h1]
      simp [relNeighborhood, mem_relDiag, eq_comm]
    · right
      intro x y
      rw [← hmem_iff x y, h2]
      obtain ⟨s, hs, hxy⟩ := A.cover x y
      exact ⟨s, hs, hxy⟩
  · intro hperm R hR
    let r : X → X → Prop := fun x y => y ∈ relNeighborhood R x
    have heq : Equivalence r :=
      (isClosedSubset_iff_equivalence A hR.subset_colors hR.nonempty).mp hR
    have hinv : ∀ g : G, ∀ x y : X, r (g • x) (g • y) ↔ r x y := by
      intro g x y
      constructor
      · rintro ⟨s, hsR, hxy⟩
        have hs_col := hR.subset_colors hsR
        simp only [schurianScheme, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
          true_and] at hs_col
        obtain ⟨⟨a, b⟩, rfl⟩ := hs_col
        refine ⟨twoOrbit G a b, hsR, ?_⟩
        obtain ⟨h, h1, h2⟩ := hxy
        exact ⟨g⁻¹ * h, by rw [mul_smul, h1, inv_smul_smul], by rw [mul_smul, h2, inv_smul_smul]⟩
      · rintro ⟨s, hsR, hxy⟩
        have hs_col := hR.subset_colors hsR
        simp only [schurianScheme, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
          true_and] at hs_col
        obtain ⟨⟨a, b⟩, rfl⟩ := hs_col
        refine ⟨twoOrbit G a b, hsR, ?_⟩
        obtain ⟨h, h1, h2⟩ := hxy
        exact ⟨g * h, by rw [mul_smul, h1], by rw [mul_smul, h2]⟩
    rcases hperm r heq hinv with hdiag | huniv
    · left
      ext s
      simp only [Finset.mem_singleton]
      constructor
      · intro hsR
        obtain ⟨⟨x, y⟩, hxy⟩ := A.nonempty_color s (hR.subset_colors hsR)
        have hxy_eq : x = y := (hdiag x y).mp ⟨s, hsR, hxy⟩
        exact (A.existsUnique_color x y).unique ⟨hR.subset_colors hsR, hxy⟩
          ⟨A.diag_mem, hxy_eq⟩
      · rintro rfl
        exact hR.diag_mem
    · right
      refine Finset.Subset.antisymm hR.subset_colors ?_
      intro s hs_col
      obtain ⟨⟨x, y⟩, hxy⟩ := A.nonempty_color s hs_col
      obtain ⟨s', hs'R, hxy'⟩ := huniv x y
      have := (A.existsUnique_color x y).unique ⟨hs_col, hxy⟩ ⟨hR.subset_colors hs'R, hxy'⟩
      exact this ▸ hs'R
-- DOCS_END_MAIN

end Lemmata.WlPolynomialFactoring
