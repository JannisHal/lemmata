module

public import Lemmata.BoundedIndependence.LPPCP.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Sigma

/-! Nonnegative rank in witness form. A factorization indexed by any finite type can
be used; no minimizer or matrix ordering is required. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP
variable {X Y X' Y' I : Type} {M N : X → Y → ℝ} {r s : ℕ}

structure Factorization (M : X → Y → ℝ) (I : Type) [Fintype I] where
  left : I → X → ℝ
  right : I → Y → ℝ
  left_nn : ∀ i x, 0 ≤ left i x
  right_nn : ∀ i y, 0 ≤ right i y
  expand : ∀ x y, M x y = ∑ i, left i x * right i y

def RankLE (M : X → Y → ℝ) (r : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I), Fintype.card I ≤ r ∧ Nonempty (Factorization M I)

def RankLB (M : X → Y → ℝ) (b : ℝ) : Prop := ∀ r : ℕ, RankLE M r → b ≤ r

lemma Factorization.normalize [Fintype X] [Nonempty X] [Fintype I]
    (P : Factorization M I) (hM : ∀ x y, M x y ≤ 1) (i : I) :
    ∃ (f : X → ℝ) (g : Y → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧ (∀ y, 0 ≤ g y ∧ g y ≤ 1) ∧
      (fun x y => P.left i x * P.right i y) = (fun x y => f x * g y) := by
  obtain ⟨z,_,hz⟩ := exists_max_image univ (P.left i) univ_nonempty
  have h (x : X) := hz x (mem_univ _)
  rcases (P.left_nn i z).eq_or_lt with he|hp
  · have hx (x : X) := le_antisymm ((h x).trans he.ge) (P.left_nn i x)
    exact ⟨fun _ => 0, fun _ => 0, by simp, by simp, by simp [hx]⟩
  · refine ⟨fun x => P.left i x / P.left i z, fun y => P.left i z * P.right i y,
      fun x => ⟨div_nonneg (P.left_nn i x) hp.le, (div_le_one hp).mpr (h x)⟩, ?_, ?_⟩
    · intro y
      refine ⟨mul_nonneg hp.le (P.right_nn i y), le_trans ?_ (hM z y)⟩
      rw [P.expand]
      exact single_le_sum (f := fun j => P.left j z * P.right j y)
        (fun j _ => mul_nonneg (P.left_nn j z) (P.right_nn j y)) (mem_univ i)
    · funext x y; field_simp

namespace RankLE
lemma mono (h : RankLE M r) (hrs : r ≤ s) : RankLE M s := by
  obtain ⟨I, i, hc, h⟩ := h; exact ⟨I, i, hc.trans hrs, h⟩

lemma restrict (h : RankLE M r) (u : X' → X) (v : Y' → Y) :
    RankLE (fun x y => M (u x) (v y)) r := by
  obtain ⟨I, i, hc, ⟨P⟩⟩ := h
  exact ⟨I, i, hc, ⟨⟨fun j x => P.left j (u x), fun j y => P.right j (v y),
    fun j x => P.left_nn j _, fun j y => P.right_nn j _, fun x y => P.expand _ _⟩⟩⟩

lemma scale (h : RankLE M r) {a : ℝ} (ha : 0 ≤ a) : RankLE (fun x y => a * M x y) r := by
  obtain ⟨I, i, hc, ⟨P⟩⟩ := h
  refine ⟨I, i, hc, ⟨⟨fun j x => a * P.left j x, P.right,
    fun j x => mul_nonneg ha (P.left_nn j x), P.right_nn, ?_⟩⟩⟩
  intro x y; rw [P.expand, mul_sum]; simp only [mul_assoc]

lemma add (h : RankLE M r) (g : RankLE N s) : RankLE (fun x y => M x y + N x y) (r+s) := by
  obtain ⟨I, i, hi, ⟨P⟩⟩ := h
  obtain ⟨J, j, hj, ⟨Q⟩⟩ := g
  refine ⟨I ⊕ J, inferInstance, by simpa using Nat.add_le_add hi hj,
    ⟨⟨Sum.elim P.left Q.left, Sum.elim P.right Q.right, ?_, ?_, ?_⟩⟩⟩
  · rintro (k|k); exact P.left_nn k; exact Q.left_nn k
  · rintro (k|k); exact P.right_nn k; exact Q.right_nn k
  · intro x y; rw [P.expand, Q.expand, Fintype.sum_sum_type]; rfl

lemma mul (h : RankLE M r) (g : RankLE N s) : RankLE (fun x y => M x y * N x y) (r*s) := by
  obtain ⟨I, i, hi, ⟨P⟩⟩ := h
  obtain ⟨J, j, hj, ⟨Q⟩⟩ := g
  refine ⟨I × J, inferInstance, by simpa using Nat.mul_le_mul hi hj,
    ⟨⟨fun k x => P.left k.1 x * Q.left k.2 x, fun k y => P.right k.1 y * Q.right k.2 y,
    fun k x => mul_nonneg (P.left_nn _ _) (Q.left_nn _ _),
    fun k y => mul_nonneg (P.right_nn _ _) (Q.right_nn _ _), ?_⟩⟩⟩
  intro x y; rw [P.expand, Q.expand, Fintype.sum_prod_type, sum_mul]
  apply sum_congr rfl; intro a _; rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring

lemma sum {ι : Type} (s : Finset ι) (M : ι → X → Y → ℝ) (r : ι → ℕ)
    (h : ∀ i ∈ s, RankLE (M i) (r i)) : RankLE (fun x y => ∑ i ∈ s, M i x y) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Empty, inferInstance, by simp, ⟨⟨Empty.elim, Empty.elim, ?_, ?_, by simp⟩⟩⟩ <;>
      intro i <;> cases i
  | @insert i s hi ih =>
    simp_rw [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

lemma one (f : X → ℝ) (g : Y → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ y, 0 ≤ g y) :
    RankLE (fun x y => f x * g y) 1 :=
  ⟨Unit, inferInstance, by simp, ⟨⟨fun _ => f, fun _ => g, fun _ => hf, fun _ => hg, by simp⟩⟩⟩

lemma const {c : ℝ} (hc : 0 ≤ c) : RankLE (fun (_ : X) (_ : Y) => c) 1 := by
  simpa using one (fun _ : X => c) (fun _ : Y => 1) (fun _ => hc) (by simp)
end RankLE

/-- An exact reduction: the encoded column is independent of the row. -/
lemma transfer {Z : Type} {T : X → Z → ℝ} {a b L : ℝ} (E : Y → Z)
    (ha : 0 < a) (hb : 0 ≤ b) (h : ∀ x y, a * M x y = b * T x (E y) + N x y)
    (hN : RankLE N r) (hM : RankLB M L) : RankLB T (L - r) := by
  intro s hT
  have he : M = fun x y => a⁻¹ * (b * T x (E y) + N x y) := by
    funext x y; rw [← h, inv_mul_cancel_left₀ ha.ne']
  have hs : RankLE M (s+r) := he.symm ▸
    (((hT.restrict id E).scale hb).add hN).scale (inv_nonneg.mpr ha.le)
  have := hM _ hs; push_cast at this; linarith

end LPPCP
