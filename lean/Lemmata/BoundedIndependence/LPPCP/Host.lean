module

public import Lemmata.BoundedIndependence.LPPCP.Thin

/-! A regular 3-XOR host with linear dual distance. The first slot partition is
fixed; the other two are independently permuted. Every short nonempty set of rows
has a variable appearing exactly once, a stronger property than non-dependence. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP
variable {n L t m : ℕ}

lemma Law.exists_lt {X : Type} [Fintype X] (μ : Law X) {f : X → ℝ} {a : ℝ}
    (h : μ.avg f < a) : ∃ x, f x < a := by
  by_contra! h'
  exact h.not_ge ((μ.const a).symm.trans_le (μ.mono h'))

namespace Host
lemma good_perms (hL : 1 ≤ L) (ht : (t:ℝ) ≤ fraction L * n) :
    ∃ σ τ : Perm (n*L), ∀ S : Mask (n*L), S.card ≤ t → S ≠ ∅ → bad n L σ τ S < 1 := by
  let μ := Law.uniform (Perm (n*L))
  let F := fun σ τ => ∑ j ∈ range t, ∑ S ∈ layer (n*L) (j+1), bad n L σ τ S
  have he : μ.avg (fun σ => μ.avg (F σ)) < 1 := by
    unfold F
    simp only [Law.sum μ (range t)]
    apply lt_of_le_of_lt (b := ∑ j ∈ range t, (1/4:ℝ)^(j+1))
    · apply sum_le_sum; intro j hj
      exact expected_bad hL (Nat.succ_pos j) ((Nat.cast_le.mpr (mem_range.mp hj)).trans ht)
    · simp only [pow_succ, ← sum_mul]
      linarith only [geom_sum_mul (1/4:ℝ) t, show 0 ≤ (1/4:ℝ)^t by positivity]
  obtain ⟨σ,hσ⟩ := μ.exists_lt he
  obtain ⟨τ,hτ⟩ := μ.exists_lt hσ
  refine ⟨σ,τ,?_⟩
  intro S hs hn
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hn)
  have hj : S.card-1 ∈ range t := mem_range.mpr (by omega)
  have hS : S ∈ layer (n*L) (S.card-1+1) := (mem_layer _).mpr (by omega)
  apply lt_of_le_of_lt _ hτ
  exact (single_le_sum (f := bad n L σ τ) (fun _ _ => bad_nn _ _ _) hS).trans
    (single_le_sum (f := fun j => ∑ S ∈ layer (n*L) (j+1), bad n L σ τ S)
      (fun _ _ => sum_nonneg fun _ _ => bad_nn _ _ _) hj)

/-- In a non-thin projection at least one group is hit only once. -/
lemma unique_slot {S : Mask m} {f : Fin m → Fin n} (h : S.card/2 < (S.image f).card) :
    ∃ j : Fin n, ∃ i ∈ S, ∀ b ∈ S, f b = j ↔ b = i := by
  by_contra! hn
  have hl (j) (hj : j ∈ S.image f) : 2 ≤ (S.filter fun i => f i = j).card := by
    obtain ⟨i,hi,he⟩ := mem_image.mp hj
    obtain ⟨b,hb,hb'⟩ := hn j i hi
    have hbne : i ≠ b := by rintro rfl; simp [he] at hb'
    have he' : f b = j := by by_contra h'; simp [h', Ne.symm hbne] at hb'
    exact one_lt_card.mpr ⟨i,mem_filter.mpr ⟨hi,he⟩,b,mem_filter.mpr ⟨hb,he'⟩,hbne⟩
  have hu := sum_le_sum hl
  rw [← card_eq_sum_card_image, sum_const, smul_eq_mul] at hu
  omega

def label (c : Fin 3) (j : Fin n) : Fin (3*n) := finProdFinEquiv (c,j)
@[simp] private lemma label_eq {c d : Fin 3} {j k : Fin n} : label c j = label d k ↔ c=d ∧ j=k := by
  simp [label]

def rows (f g h : Fin m → Fin n) : System (3*n) m :=
  fun i => {label 0 (f i),label 1 (g i),label 2 (h i)}

private lemma arity (f g h : Fin m → Fin n) (i : Fin m) : (rows f g h i).card = 3 := by
  simp [rows]

private lemma group_size (σ : Perm (n*L)) (j : Fin n) :
    (univ.filter fun i => group n L (σ i) = j).card = L := by
  have he : (univ.filter fun i => group n L (σ i) = j) = (slots L {j}).map σ.symm.toEmbedding := by
    ext i; simp [slots]
  rw [he, card_map, slots_card]; simp

private lemma occurrences (σ τ : Perm (n*L)) (j : Fin (3*n)) :
    (univ.filter fun i => j ∈ rows (group n L) (group n L ∘ σ) (group n L ∘ τ) i).card = L := by
  obtain ⟨⟨c,j⟩,rfl⟩ := (finProdFinEquiv (m := 3) (n := n)).surjective j
  change (univ.filter fun i => label c j ∈ _).card = L
  fin_cases c
  · simpa [rows,eq_comm] using group_size (L := L) 1 j
  · simpa [rows,eq_comm] using group_size σ j
  · simpa [rows,eq_comm] using group_size τ j

private lemma unique_row {σ τ : Perm (n*L)} {S : Mask (n*L)} (h : bad n L σ τ S < 1) :
    ∃ j : Fin (3*n), ∃ i ∈ S, ∀ b ∈ S,
      j ∈ rows (group n L) (group n L ∘ σ) (group n L ∘ τ) b ↔ b=i := by
  by_cases h₀ : S.card/2 < (S.image (group n L)).card
  · obtain ⟨j,i,hi,he⟩ := unique_slot h₀
    exact ⟨label 0 j,i,hi,fun b hb => by simpa [rows,eq_comm] using he b hb⟩
  by_cases h₁ : S.card/2 < (S.image (group n L ∘ σ)).card
  · obtain ⟨j,i,hi,he⟩ := unique_slot h₁
    exact ⟨label 1 j,i,hi,fun b hb => by simpa [rows,eq_comm] using he b hb⟩
  by_cases h₂ : S.card/2 < (S.image (group n L ∘ τ)).card
  · obtain ⟨j,i,hi,he⟩ := unique_slot h₂
    exact ⟨label 2 j,i,hi,fun b hb => by simpa [rows,eq_comm] using he b hb⟩
  simp only [bad,thin,card_map] at h
  simp only [map_eq_image,image_image,Equiv.coe_toEmbedding,
    ite_eq_left (le_of_not_gt h₀),ite_eq_left (le_of_not_gt h₁),ite_eq_left (le_of_not_gt h₂)] at h
  norm_num at h

lemma independent {A : System n m} {S : Mask m} {i : Fin m} {j : Fin n} (hi : i ∈ S)
    (hj : ∀ b ∈ S, j ∈ A b ↔ b = i) : ∃ z, parity S (eval A z) = true := by
  refine ⟨flip j (zeroWord n), bit_inj ?_⟩
  rw [bit_parity, chi, ← mul_prod_erase _ _ hi]
  have he (b) : bit (eval A (flip j (zeroWord n)) b) = if j ∈ A b then -1 else 1 := by
    rw [eval, bit_parity, chi_flip]
    have h : chi (A b) (zeroWord n) = 1 := by simp [chi, zeroWord, bit]
    rw [h]
  rw [he, ite_eq_left ((hj _ hi).mpr rfl), prod_eq_one, mul_one]
  · rfl
  · intro b hb
    rw [he, ite_eq_right (mt (hj b (mem_erase.mp hb).2).mp (mem_erase.mp hb).1)]

lemma distinct {A : System n m} (ht : 2 ≤ t) (hd : DualDistance A t) : Function.Injective A := by
  intro i j he; by_contra hn
  obtain ⟨z,hz⟩ := hd {i,j} (by simpa [hn] using ht) (by simp)
  rw [← bit_inj.eq_iff, bit_parity, chi, prod_insert (by simpa using hn : i ∉ ({j} : Mask m)),
    prod_singleton, eval, eval, he, ← pow_two, bit_sq] at hz
  norm_num [bit] at hz

/-- A fixed host with `3n` variables and `nL` rows. -/
theorem regular_host (hL : 1 ≤ L) (ht : (t:ℝ) ≤ fraction L * n) (ht' : 2 ≤ t) :
    ∃ A : System (3*n) (n*L), Regular3Xor A L ∧ DualDistance A t := by
  obtain ⟨σ,τ,h⟩ := good_perms hL ht
  let A := rows (group n L) (group n L ∘ σ) (group n L ∘ τ)
  have hd : DualDistance A t := by
    intro S hs hn; obtain ⟨j,i,hi,hj⟩ := unique_row (h S hs hn)
    exact independent hi hj
  exact ⟨A, ⟨arity _ _ _, occurrences σ τ, distinct ht' hd⟩, hd⟩
end Host
end LPPCP
