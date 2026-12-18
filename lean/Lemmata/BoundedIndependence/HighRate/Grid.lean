module

public import Lemmata.BoundedIndependence.HighRate.Code
public import Lemmata.BoundedIndependence.HighRate.Inner
public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Exponential
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! The split matroids of Appendix D of the main paper. The ground set contains a grid
`Fin K × Fin L × Fin Q`: for every outer position `i`, inner position `j` and letter `q` one
element. A word over the field, read through the bit serialization `σ` and the inner code `U`,
selects one element in every grid position (`crow`). The centers are the words of a
Reed--Solomon code, the cap of every center is `m - d` with `m = K L`, and the words of the
shifted code give bases. -/
noncomputable section
open Finset
open FixedHost FixedHost.Rank FixedHost.Rank.SplitMatroid
open scoped Classical
set_option linter.unusedSectionVars false
namespace HighRate
variable {F E : Type} [_root_.Field F] [Fintype F] [DecidableEq E] [Fintype E]
  {K L Q h : ℕ}

section Rows
variable (e : Fin K × Fin L × Fin Q ↪ E) (U : F → (Fin L → Fin Q)) (σ : Cube (Fin h) ≃ F)

/-- The symbol in outer position `i` of a bit word. -/
def symbol (z : Cube (Bits K h)) (i : Fin K) : F := σ (block z i)

/-- The element selected in grid position `(i,j)`. -/
def cell (z : Cube (Bits K h)) (p : Fin K × Fin L) : E := e (p.1, p.2, U (symbol σ z p.1) p.2)

lemma cell_inj (z : Cube (Bits K h)) : Function.Injective (cell e U σ z) := by
  intro p p' hp
  have := e.injective hp
  simp only [Prod.mk.injEq] at this
  exact Prod.ext this.1 this.2.1

/-- The grid elements selected by a bit word. -/
def crow (z : Cube (Bits K h)) : Finset E := univ.image (cell e U σ z)

@[simp] lemma crow_card (z : Cube (Bits K h)) : (crow e U σ z).card = K * L := by
  rw [crow, card_image_of_injective _ (cell_inj e U σ z), card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]

lemma cell_mem (z z' : Cube (Bits K h)) (p : Fin K × Fin L) :
    cell e U σ z p ∈ crow e U σ z' ↔ U (symbol σ z p.1) p.2 = U (symbol σ z' p.1) p.2 := by
  constructor
  · intro hp
    obtain ⟨p', _, he⟩ := mem_image.mp hp
    have := e.injective he
    simp only [Prod.mk.injEq] at this
    obtain ⟨h1, h2, h3⟩ := this
    have hp' : p' = p := Prod.ext h1 h2
    subst hp'
    exact h3.symm
  · intro hp
    refine mem_image.mpr ⟨p, mem_univ _, ?_⟩
    simp only [cell]
    rw [hp]

/-- Intersections count agreements of the inner words, position by position. -/
lemma crow_inter (z z' : Cube (Bits K h)) :
    (crow e U σ z ∩ crow e U σ z').card =
      ∑ i, agree (U (symbol σ z i)) (U (symbol σ z' i)) := by
  have he : crow e U σ z ∩ crow e U σ z' =
      (univ.filter fun p : Fin K × Fin L =>
        U (symbol σ z p.1) p.2 = U (symbol σ z' p.1) p.2).image (cell e U σ z) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hx1, hx2⟩ := mem_inter.mp hx
      obtain ⟨p, _, rfl⟩ := mem_image.mp hx1
      exact mem_image.mpr ⟨p, mem_filter.mpr ⟨mem_univ _, (cell_mem e U σ z z' p).mp hx2⟩, rfl⟩
    · intro hx
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hx
      exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_univ _),
        (cell_mem e U σ z z' p).mpr (mem_filter.mp hp).2⟩
  rw [he, card_image_of_injective _ (cell_inj e U σ z), card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  unfold agree
  rw [card_filter]

/-- The bit serialization of a field word. -/
lemma symbol_asWord (f : Vec F K) (i : Fin K) : symbol σ (asWord σ f) i = f i :=
  σ.apply_symm_apply (f i)

end Rows

section Separation
variable {U : F → (Fin L → Fin Q)}

/-- Few outer agreements give few grid agreements. -/
lemma inter_le (hU : ∀ b c, b ≠ c → agree (U b) (U c) < h) (hhL : h ≤ L)
    (f g : Vec F K) {s : ℕ} (hs : (univ.filter fun i => f i = g i).card ≤ s) :
    ∑ i, agree (U (f i)) (U (g i)) ≤ K * h + s * (L - h) := by
  have hb : ∀ i, agree (U (f i)) (U (g i)) ≤ h + (if f i = g i then L - h else 0) := by
    intro i
    split_ifs with hi
    · rw [hi]
      have : agree (U (g i)) (U (g i)) ≤ L := by
        unfold agree; exact (card_le_univ _).trans (by simp)
      omega
    · have := hU _ _ hi; omega
  calc ∑ i, agree (U (f i)) (U (g i)) ≤ ∑ i, (h + (if f i = g i then L - h else 0)) :=
        sum_le_sum fun i _ => hb i
    _ = K * h + (univ.filter fun i => f i = g i).card * (L - h) := by
        rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_ite,
          sum_const_zero, add_zero, sum_const, smul_eq_mul]
    _ ≤ K * h + s * (L - h) := by
        have := Nat.mul_le_mul_right (L - h) hs
        omega
end Separation

section Matroid
variable (v : Fin K ≃ F) (k d : ℕ) (e : Fin K × Fin L × Fin Q ↪ E)
  (U : F → (Fin L → Fin Q)) (σ : Cube (Fin h) ≃ F)

/-- Parameters for which the cap construction works: `h ≤ L`, inner words agree in fewer than
`h` positions, and `2d ≤ (K - k)(L - h)`. -/
structure Admissible (K h k d : ℕ) (U : F → (Fin L → Fin Q)) : Prop where
  hL : h ≤ L
  inner : ∀ b c, b ≠ c → agree (U b) (U c) < h
  room : 2 * d ≤ (K - k) * (L - h)
  kK : k ≤ K

variable {k d e U σ}

/-- The center of a codeword. -/
def center (x : rs v k) : Finset E := crow e U σ (asWord σ x.val)

/-- The basis of a shifted codeword. -/
def column (y : rs v k) : Finset E := crow e U σ (asWord σ (y.val + shift v k))

lemma center_inter_le (hA : Admissible K h k d U) {x x' : rs v k} (hx : x ≠ x') :
    (center v (e := e) (U := U) (σ := σ) x ∩ center v (e := e) (U := U) (σ := σ) x').card +
      K * L ≤ (K * L - d) + (K * L - d) := by
  rw [center, center, crow_inter]
  simp only [symbol_asWord]
  have ha := agree_lt v x.property x'.property (fun h => hx (Subtype.ext h))
  have hi := inter_le hA.inner hA.hL x.val x'.val (s := k - 1) (by omega)
  have hroom := hA.room
  have hkK := hA.kK
  have hLh := hA.hL
  -- K L = K h + K (L - h)
  have hKL : K * L = K * h + K * (L - h) := by rw [← Nat.mul_add, Nat.add_sub_cancel' hLh]
  have h1 : (k - 1) * (L - h) + (K - k) * (L - h) ≤ K * (L - h) := by
    rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by omega)
  omega

lemma column_inter_le (hA : Admissible K h k d U) (x y : rs v k) :
    (column v (e := e) (U := U) (σ := σ) y ∩ center v (e := e) (U := U) (σ := σ) x).card ≤
      K * L - d := by
  rw [column, center, crow_inter]
  simp only [symbol_asWord]
  have ha := agree_shift_le v x.property y.property
  have ha' : (univ.filter fun i => y.val i + shift v k i = x.val i).card ≤ k := by
    convert ha using 2; ext i; simp [eq_comm]
  have hi := inter_le hA.inner hA.hL (y.val + shift v k) x.val (s := k) (by simpa using ha')
  have hroom := hA.room
  have hkK := hA.kK
  have hLh := hA.hL
  have hKL : K * L = K * h + K * (L - h) := by rw [← Nat.mul_add, Nat.add_sub_cancel' hLh]
  have h1 : k * (L - h) + (K - k) * (L - h) = K * (L - h) := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hkK]
  omega

/-- The capped-set rules of the matroid. -/
def rules (hA : Admissible K h k d U) : Rules E (rs v k) where
  rank := K * L
  flat x := center v (e := e) (U := U) (σ := σ) x
  cap _ := K * L - d
  separate _ _ hx := center_inter_le v hA hx

lemma column_base (hA : Admissible K h k d U) (y : rs v k) :
    (rules v (e := e) (σ := σ) hA).Base (column v (e := e) (U := U) (σ := σ) y) := by
  refine ⟨by simp [rules, column], fun x => ?_⟩
  exact column_inter_le v hA x y

lemma exists_base (hA : Admissible K h k d U) : ∃ B, (rules v (e := e) (σ := σ) hA).Base B :=
  ⟨_, column_base v hA 0⟩

/-- The matroid. -/
def matroid (hA : Admissible K h k d U) : Matroid E :=
  (rules v (e := e) (σ := σ) hA).realize (exists_base v hA)

lemma isBase (hA : Admissible K h k d U) (B : Finset E) :
    (matroid v (e := e) (σ := σ) hA).IsBase B ↔
      B.card = K * L ∧ ∀ x : rs v k, (B ∩ center v (e := e) (U := U) (σ := σ) x).card ≤ K * L - d :=
  (rules v (e := e) (σ := σ) hA).isBase _ _

lemma column_isBase (hA : Admissible K h k d U) (y : rs v k) :
    (matroid v (e := e) (σ := σ) hA).IsBase (column v (e := e) (U := U) (σ := σ) y) :=
  (isBase v hA _).mpr (column_base v hA y)

/-- All caps are equal, between half the rank and the rank. -/
theorem uniformCaps (hA : Admissible K h k d U) (hd : 0 < d) :
    UniformCaps (matroid v (e := e) (σ := σ) hA) := by
  refine ⟨rs v k, inferInstance, rules v (e := e) (σ := σ) hA, exists_base v hA, K * L - d,
    rfl, ?_, ?_, fun x => ⟨rfl, by simp [rules, center]⟩⟩
  · change K * L - d < K * L
    have : 2 * d ≤ K * L := by
      have h1 := hA.room
      have h2 : (K - k) * (L - h) ≤ K * L :=
        Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
      omega
    omega
  · change K * L ≤ (K * L - d) + (K * L - d)
    have h1 := hA.room
    have h2 : (K - k) * (L - h) ≤ K * L := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
    omega

end Matroid

end HighRate
