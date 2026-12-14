module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Local check of the deterministic numerical comparison in
notes/branching-factor-polylog-loss.md, Section 5.
The probability estimates and selection of the tree are separate arguments.
-/

namespace BranchingReuse
open Finset
noncomputable section

inductive Position (k : ℕ)
  | center
  | x (i : Fin k)
  | y (i : Fin k)
  deriving DecidableEq

open Position

structure Profile (k : ℕ) where
  c : ℝ
  x1 : Fin k → ℝ
  y1 : Fin k → ℝ
  xy : Fin k → ℝ
  cy : Fin k → ℝ

variable {k : ℕ}

def negTotal (p : Profile k) : ℝ :=
  (∑ i, (p.x1 i + p.y1 i)) + ((k : ℝ) - 1) * p.c

def acc (D : Finset (Position k)) (a b : ℝ) : ℝ :=
  if D.card ≤ 1 then a else b

/-- The one-bit comparisons, full-core zero, and boundary test.
All means can be multiplied through by the common nonnegative column weight.
The error parameter then bounds the corresponding scaled error. -/
structure Local (p : Profile k) (D : Finset (Position k)) (a b e : ℝ) : Prop where
  size : D.card ≤ 2
  nonnegXY : ∀ i, 0 ≤ p.xy i
  nonnegCY : ∀ i, 0 ≤ p.cy i
  outsideX : ∀ i, x i ∉ D → p.x1 i ≤ e
  outsideY : ∀ i, y i ∉ D → p.y1 i ≤ e
  outsideC : center ∉ D → p.c ≤ e
  stepX : ∀ i, y i ∉ D → p.x1 i ≤ (1 + acc D a b) * p.xy i + e
  stepYX : ∀ i, x i ∉ D → p.y1 i ≤ (1 + acc D a b) * p.xy i + e
  stepYC : ∀ i, center ∉ D → p.y1 i ≤ (1 + acc D a b) * p.cy i + e
  stepC : ∀ i, y i ∉ D → p.c ≤ (1 + acc D a b) * p.cy i + e
  boundary : ∀ i, x i ∈ D → y i ∈ D → p.x1 i ≤ e

variable {D : Finset (Position k)} {a b e : ℝ} {p : Profile k}

lemma acc_le (h : b ≤ a) : acc D a b ≤ a := by
  unfold acc
  split <;> simp_all

lemma acc_of_pair {u v : Position k} (hu : u ∈ D) (hv : v ∈ D) (hne : u ≠ v) :
    acc D a b = b := by
  have hs : ({u,v} : Finset (Position k)) ⊆ D := by simp [insert_subset_iff,hu,hv]
  have hcard := card_le_card hs
  simp [hne] at hcard
  exact ite_eq_right (by omega)

lemma no_three {u v w : Position k} (hD : D.card ≤ 2)
    (hu : u ∈ D) (hv : v ∈ D) (hne : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    w ∉ D := by
  intro hw
  have hs : ({u,v,w} : Finset (Position k)) ⊆ D := by simp [insert_subset_iff,hu,hv,hw]
  have hcard := card_le_card hs
  simp [hne, huw, hvw] at hcard
  omega

lemma two_singles (h : Local p D a b e) (ha : b ≤ a) (hb : 0 ≤ b) (i : Fin k) :
    p.x1 i + p.y1 i ≤ (1 + a) * p.xy i +
      (if center ∈ D then 0 else (1 + b) * p.cy i) + 2 * e := by
  have hxy := h.nonnegXY i
  have hcy := h.nonnegCY i
  have ha0 := hb.trans ha
  have hbudget : 0 ≤ (if center ∈ D then 0 else (1 + b) * p.cy i) := by
    split
    · exact le_rfl
    · exact mul_nonneg (by linarith) hcy
  have ha' := mul_le_mul_of_nonneg_right (acc_le (D := D) ha) hxy
  by_cases hx : x i ∈ D
  · by_cases hy : y i ∈ D
    · have hc := no_three (w := center) h.size hx hy (by simp) (by simp) (by simp)
      have hstep := h.stepYC i hc
      rw [acc_of_pair hx hy (by simp)] at hstep
      rw [ite_eq_right hc]
      linarith [h.boundary i hx hy, mul_nonneg (show 0 ≤ 1 + a by linarith) hxy]
    · linarith [h.stepX i hy, h.outsideY i hy]
  · linarith [h.stepYX i hx, h.outsideX i hx]

lemma center_budget (hk : 1 ≤ k) (h : Local p D a b e) (ha : b ≤ a)
    (hb : 0 ≤ b) (hka : (k : ℝ) * a ≤ 1) (hc : center ∈ D) :
    ((k : ℝ) - 1) * p.c ≤ (1 + b) * (∑ i, p.cy i) + ((k : ℝ) - 1) * e := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  by_cases hy : ∃ i, y i ∈ D
  · obtain ⟨j,hj⟩ := hy
    have hsum : (∑ _i ∈ univ.erase j, p.c) ≤
        ∑ i ∈ univ.erase j, ((1 + b) * p.cy i + e) := by
      apply sum_le_sum
      intro i hi
      have hij := (mem_erase.mp hi).1
      have hno := no_three (w := y i) h.size hc hj (by simp) (by simp)
        (by simp [Ne.symm hij])
      have hs := h.stepC i hno
      rwa [acc_of_pair hc hj (by simp)] at hs
    have hsub : (∑ i ∈ univ.erase j, p.cy i) ≤ ∑ i, p.cy i :=
      sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (fun i _ _ => h.nonnegCY i)
    rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, card_erase_of_mem (mem_univ j),
      card_univ, Fintype.card_fin, nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub hk,
      Nat.cast_one] at hsum
    exact hsum.trans (add_le_add_left (mul_le_mul_of_nonneg_left hsub (by linarith)) _)
  · have hsum : (∑ _i : Fin k, p.c) ≤ ∑ i, ((1 + a) * p.cy i + e) := by
      apply sum_le_sum
      intro i _
      have hs := h.stepC i (fun hmem => hy ⟨i,hmem⟩)
      linarith [mul_le_mul_of_nonneg_right (acc_le (D := D) ha) (h.nonnegCY i)]
    rw [sum_add_distrib, ← mul_sum, sum_const, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, nsmul_eq_mul] at hsum
    have hcoeff : ((k : ℝ) - 1) * (1 + a) ≤ (k : ℝ) * (1 + b) := by
      linarith [mul_nonneg (show 0 ≤ (k : ℝ) by linarith) hb]
    have hmass : 0 ≤ ∑ i, p.cy i := sum_nonneg (fun i _ => h.nonnegCY i)
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < k by linarith)
    linarith [mul_le_mul_of_nonneg_left hsum (show 0 ≤ (k : ℝ) - 1 by linarith),
      mul_le_mul_of_nonneg_right hcoeff hmass]

/-- The matching comparison (15), valid for any number of branches. -/
theorem comparison (hk : 1 ≤ k) (h : Local p D a b e) (ha : b ≤ a)
    (hb : 0 ≤ b) (hka : (k : ℝ) * a ≤ 1) :
    negTotal p ≤ (1+a) * (∑ i, p.xy i) + (1+b) * (∑ i, p.cy i) +
      (3*(k : ℝ)-1)*e := by
  have hs := sum_le_sum (s := univ) (fun i _ => two_singles h ha hb i)
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  unfold negTotal
  rw [sum_add_distrib (f := fun i => (1 + a) * p.xy i +
       (if center ∈ D then 0 else (1 + b) * p.cy i)),
    sum_add_distrib (f := fun i => (1 + a) * p.xy i), ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul] at hs
  by_cases hc : center ∈ D
  · simp only [hc, ite_true, sum_const_zero] at hs
    linarith [center_budget hk h ha hb hka hc]
  · simp only [hc, ite_false, ← mul_sum] at hs
    linarith [mul_le_mul_of_nonneg_left (h.outsideC hc)
      (show 0 ≤ (k : ℝ) - 1 by linarith)]

/-- A contradiction on the column. The mass equalities and local conditions
are the inputs from the factorization and the chosen sets. The last two
inequalities allow the ratio correction and the total additive error
to consume one quarter of the deficit each. -/
theorem deficit {r : ℕ} (hk : 1 ≤ k) (P : Fin r → Profile k)
    (deps : Fin r → Finset (Position k)) (B₁ B₂ : ℝ)
    (ha : b ≤ a) (hb : 0 ≤ b)
    (hka : (k : ℝ) * a ≤ 1/20) (hkb : (k : ℝ)^2 * b ≤ 1/20)
    (localChecks : ∀ j, Local (P j) (deps j) a b e)
    (neg : (∑ j, negTotal (P j)) = ((k : ℝ)^2 + 1) * B₁)
    (posX : (∑ j, ∑ i, (P j).xy i) = (k : ℝ) * B₂)
    (posY : (∑ j, ∑ i, (P j).cy i) = (k : ℝ) * ((k : ℝ)-1) * B₂)
    (hB₁ : 0 < B₁) (hB₂ : 0 ≤ B₂)
    (ratio : ((k : ℝ)^2 + 1/10) * (B₂-B₁) ≤ B₁/4)
    (err : (r : ℝ) * ((3*(k : ℝ)-1)*e) ≤ B₁/4) : False := by
  have hsum := sum_le_sum (s := univ) (fun j _ =>
    comparison hk (localChecks j) ha hb (by linarith))
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, neg, posX, posY] at hsum
  have hcoef : (1+a) * k + (1+b) * (k : ℝ) * ((k : ℝ)-1) ≤ (k : ℝ)^2 + 1/10 := by
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) k) hb]
  linarith [mul_le_mul_of_nonneg_right hcoef hB₂]

end
end BranchingReuse

namespace BranchingReuse.Geometry
open Finset
noncomputable section
open scoped Classical

/-- Each actual tree is obtained by bijectively labeling these roles.
Leaves with owner none are joined to the center. -/
inductive Vertex (k : ℕ) (L : Type)
  | center
  | x (i : Fin k)
  | y (i : Fin k)
  | endpoint (i : Fin k)
  | leaf (z : L)

open Vertex
variable {k : ℕ} {L : Type} [Fintype L]

def parent (o : L → Option (Fin k)) : Vertex k L → Vertex k L
  | center => center
  | y _ => center
  | x i => y i
  | endpoint i => x i
  | leaf z => match o z with
    | none => center
    | some i => endpoint i

def bit (p : Prop) : ℝ := if p then 1 else 0

def byChild (w : Vertex k L → ℝ) : ℝ :=
    (∑ i, (w (y i) + w (x i) + w (endpoint i))) + ∑ z, w (leaf z)

/-- Number of marked vertices minus one minus number of internal edges.
All edges are counted once, at the nonroot child. -/
def slack (o : L → Option (Fin k)) (S : Set (Vertex k L)) : ℝ :=
    bit (center ∈ S) + byChild (fun z => bit (z ∈ S)) - 1 -
      byChild (fun z => bit (z ∈ S ∧ parent o z ∈ S))

def escape (o : L → Option (Fin k)) (S : Set (Vertex k L)) (z : Vertex k L) : ℝ :=
  bit (z ∈ S ∧ parent o z ∉ S)

lemma escapes (o : L → Option (Fin k)) (S : Set (Vertex k L)) :
    slack o S = bit (center ∈ S) - 1 + byChild (escape o S) := by
  have eq : ∀ z : Vertex k L, escape o S z = bit (z ∈ S) - bit (z ∈ S ∧ parent o z ∈ S) := by
    intro z
    by_cases h : z ∈ S <;> by_cases hp : parent o z ∈ S <;> simp [escape, bit, h, hp]
  unfold slack byChild
  simp only [eq, sum_add_distrib, sum_sub_distrib]
  ring

/-- Center and every branch other than i, without leaves. -/
def remaining (i : Fin k) : Set (Vertex k L) :=
  {z | match z with
        | center => True
        | x j | y j | endpoint j => j ≠ i
        | leaf _ => False}

def reservoir (o : L → Option (Fin k)) : Set (Vertex k L) :=
  {z | match z with
        | leaf u => o u = none
        | _ => False}

lemma witness_zero {i : Fin k} {o : L → Option (Fin k)}
    {U D : Set (Vertex k L)}
    (inside : remaining i ⊆ U)
    (outside : U ⊆ remaining i ∪ D ∪ reservoir o)
    (ax : x i ∉ D) (ae : endpoint i ∉ D)
    (free : ∀ z, leaf z ∈ D → o z ≠ some i) :
    slack o U = 0 := by
  have hc : center ∈ U := inside (by simp [remaining])
  have closed : ∀ v ∈ U, parent o v ∈ U := by
    intro v hv
    have ht := outside hv
    cases v with
    | center => exact hc
    | y j => exact hc
    | x j =>
      by_cases h : j = i
      · subst j
        simp [remaining, reservoir, ax] at ht
      · exact inside (by simp [parent, remaining, h])
    | endpoint j =>
      by_cases h : j = i
      · subst j
        simp [remaining, reservoir, ae] at ht
      · exact inside (by simp [parent, remaining, h])
    | leaf z =>
      cases h : o z with
      | none => simpa [parent, h] using hc
      | some j =>
        have hd : leaf z ∈ D := by simpa [remaining,reservoir,h] using ht
        have hj : j ≠ i := by
          intro hji
          subst j
          exact free z hd h
        exact inside (by simp [parent, h, remaining, hj])
  have hz : ∀ v, escape o U v = 0 := by
    intro v
    by_cases hv : v ∈ U
    · simp [escape, bit, hv, closed v hv]
    · simp [escape, bit, hv]
  rw [escapes]
  simp [bit, hc, byChild, hz]

/-- The numerical row may have completely different leaves from the witness.
Whenever its singleton contribution is large, the primary set exists,
and a stored alternative exists if needed. -/
theorem boundary_from_reuse {i : Fin k} {o : L → Option (Fin k)}
    {u : Set (Vertex k L) → ℝ} {w e : ℝ}
    {stored : Set (Set (Vertex k L))} {P : Set (Vertex k L)}
    (large : e < w → ∃ D ∈ stored, x i ∈ D → ∃ D' ∈ stored, x i ∉ D')
    (collect : ∀ D ∈ stored, D ⊆ P)
    (good : ∀ D ∈ stored, ∃ U, 0 < u U ∧ remaining i ⊆ U ∧ U ⊆ remaining i ∪ D ∪ reservoir o)
    (avoid : endpoint i ∉ P)
    (free : ∀ z, leaf z ∈ P → o z ≠ some i)
    (active : ∀ U, 0 < u U → 0 < slack o U) :
    w ≤ e := by
  by_contra! h
  obtain ⟨D,hd,alt⟩ := large h
  have hchoice : ∃ E ∈ stored, x i ∉ E := by
    by_cases hx : x i ∈ D
    · exact alt hx
    · exact ⟨D,hd,hx⟩
  obtain ⟨E,he,hx⟩ := hchoice
  obtain ⟨U,hu,lo,hi⟩ := good E he
  have hz := witness_zero lo hi hx (fun hmem => avoid (collect E he hmem))
      (fun z hmem => free z (collect E he hmem))
  exact (ne_of_gt (active U hu)) hz

end
end BranchingReuse.Geometry

namespace BranchingReuse.Geometry
open Finset
open Vertex
open scoped Classical
noncomputable section
variable {k : ℕ} {L : Type} [Fintype L]

def row (J : Finset (Position k)) (leaves : Set L) : Set (Vertex k L) :=
  {z | match z with
        | center => Position.center ∉ J
        | y i => Position.y i ∉ J
        | x i => Position.x i ∉ J
        | endpoint _ => True
        | leaf u => u ∈ leaves}

def branchCost (J : Finset (Position k)) (i : Fin k) : ℝ :=
  bit (Position.y i ∉ J ∧ Position.center ∈ J) +
  bit (Position.x i ∉ J ∧ Position.y i ∈ J) + bit (Position.x i ∈ J)

variable {o : L → Option (Fin k)} {leaves : Set L}

lemma row_slack (marked : ∀ z ∈ leaves, o z ≠ none) (J : Finset (Position k)) :
    slack o (row J leaves) =
      bit (Position.center ∉ J) - 1 + ∑ i, branchCost J i := by
  have hleaf : ∀ z, escape o (row J leaves) (leaf z) = 0 := by
    intro z
    by_cases hz : z ∈ leaves
    · cases ho : o z with
      | none => exact (marked z hz ho).elim
      | some j => simp [escape, bit, row, parent, ho]
    · simp [escape, bit, row, hz]
  rw [escapes]
  unfold byChild
  simp only [hleaf, sum_const_zero, add_zero]
  simp [branchCost, escape, parent, row]

/-- The full core, all the negative types and both positive types,
for arbitrary allowed marked leaves. -/
theorem omission_slacks (marked : ∀ z ∈ leaves, o z ≠ none) (i : Fin k) :
    slack o (row ∅ leaves) = 0 ∧
    slack o (row {Position.x i} leaves) = 1 ∧
    slack o (row {Position.y i} leaves) = 1 ∧
    slack o (row {Position.center} leaves) = (k : ℝ)-1 ∧
    slack o (row {Position.x i,Position.y i} leaves) = 1 ∧
    slack o (row {Position.center,Position.y i} leaves) = (k : ℝ)-1 := by
  have hxy : ∀ j, branchCost {Position.x i,Position.y i} j =
      if j = i then 1 else 0 := by
    intro j
    by_cases h : j = i <;> simp [branchCost, bit, h]
  have hcy : ∀ j, branchCost {Position.center,Position.y i} j = 1 := by
    intro j
    by_cases h : j = i <;> simp [branchCost, bit, h]
  simp only [row_slack marked, hxy, hcy]
  simp [branchCost, bit]
  ring

end
end BranchingReuse.Geometry

end Lemmata.SpanningTreeXcLowerBound
