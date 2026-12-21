module

public import Lemmata.RelativeNash.Exposure
public import Lemmata.RelativeNash.Scale
public import Lemmata.RelativeNash.Sharp

@[expose] public section

/-!
A hard zero-sum game at each scale. In conventional notation H is the row
payoff and a sparse row mixture loses more than b to some column. Skew
symmetry makes this exactly the same assertion as the one for columns.
-/

noncomputable section
namespace Lemmata.RelativeNash
open Finset Real Coloring SignTail Certificate Exposure Scaling
open scoped Classical

variable {I : Type} [Fintype I] [LinearOrder I]

lemma uncovered (I : Type) [Fintype I] [LinearOrder I] {k : ℕ} {b : ℝ} (hk : 0 < k)
    (hb : 0 < b) (hb' : b < 1) (ht : k ≤ threshold (Fintype.card I) b) :
    ∃ A : I → I → Bool, ∀ S : Finset I, S.card = k →
      ¬ (feasible (cut S A) b).Nonempty := by
  let h := Fintype.card I
  let B := (univ : Finset I).powersetCard k
  let W := (B ×ˢ B).biUnion (fun st => failure st.1 st.2 b)
  let N := (Fintype.card (I → I → Bool) : ℝ)
  let z := exp (-rate k b)
  obtain ⟨hkh,hub⟩ := union_bound hk hb ht
  have hc : B.card = h.choose k := by rw [card_powersetCard, card_univ]
  have hw : (W.card : ℝ) ≤ N * ((h.choose k : ℝ)^2 * z^(h-2*k)) := by
    refine le_trans (Nat.cast_le.mpr (card_biUnion_le (s := B ×ˢ B)
      (t := fun st => failure st.1 st.2 b))) ?_
    rw [Nat.cast_sum]
    calc
      _ ≤ ∑ _ ∈ B ×ˢ B, N * z^(h-2*k) := by
        apply sum_le_sum
        rintro ⟨S,T⟩ hst
        obtain ⟨hs,ht⟩ := mem_product.mp hst
        have hS := (mem_powersetCard.mp hs).2
        have hT := (mem_powersetCard.mp ht).2
        have hu := card_union_le S T
        rw [hS,hT] at hu
        have hl := one_pair S T hb.le hb'
        rw [hS] at hl
        refine hl.trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
        exact pow_le_pow_of_le_one (exp_pos _).le
          (exp_le_one_iff.mpr (neg_nonpos.mpr (exp_pos _).le))
          (Nat.sub_le_sub_left (by omega) h)
      _ = _ := by
        rw [sum_const, nsmul_eq_mul, card_product, hc, Nat.cast_mul]
        ring
  have hN : 0 < N := by unfold N; positivity
  have hlt : W.card < (univ : Finset (I → I → Bool)).card := by
    rw [card_univ]
    exact Nat.cast_lt.mp (hw.trans_lt (mul_lt_of_lt_one_right hN hub))
  obtain ⟨A,_,ha⟩ := exists_mem_notMem_of_card_lt_card hlt
  refine ⟨A,?_⟩
  intro S hs hs'
  have he : Fintype.card S = k := by rw [Fintype.card_coe, hs]
  obtain ⟨T,ht',ht''⟩ := witness (cut S A) b (he ▸ hkh) hs'
  apply ha
  have hB (U : Finset I) (hu : U.card = k) : U ∈ B :=
    mem_powersetCard.mpr ⟨subset_univ _,hu⟩
  exact mem_biUnion.mpr ⟨(S,T), mem_product.mpr ⟨hB _ hs,hB _ (ht'.trans he)⟩,
    mem_filter.mpr ⟨mem_univ _,ht''⟩⟩

omit [LinearOrder I] in
lemma positive_support_nonempty {p : I → ℝ} (hp : p ∈ distSet I) (k : ℕ)
    (hs : Small k p) : 0 < k := by
  obtain ⟨S,hc,hs⟩ := hs
  by_contra! h
  have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero (hc.trans h))
  have hz (i : I) : p i = 0 := by
    refine le_antisymm (le_of_not_gt (fun h => ?_)) (hp.1 _)
    simpa [he] using hs i h
  simpa [hz] using hp.2

/-- Sign, diagonal and skew constraints, plus the obstruction for every
real distribution of support at most k. -/
structure HardSkew (H : I → I → ℝ) (k : ℕ) (b : ℝ) : Prop where
  skew : ∀ i j, H i j = -H j i
  diag : ∀ i, H i i = 0
  off : ∀ i j, i ≠ j → H i j = 1 ∨ H i j = -1
  beat : ∀ p : I → ℝ, p ∈ distSet I → Small k p → ∃ j, b < avg p (H j)

theorem hard_skew (I : Type) [Fintype I] [LinearOrder I] {k : ℕ} {b : ℝ}
    (hb : 0 < b) (hb' : b < 1) (ht : k ≤ threshold (Fintype.card I) b) :
    ∃ H : I → I → ℝ, HardSkew H k b := by
  have hall : ∃ A : I → I → Bool, ∀ p : I → ℝ, p ∈ distSet I → Small k p →
      ∃ j, b < avg p (skew A j) := by
    by_cases hk : 0 < k
    · obtain ⟨A,ha⟩ := uncovered I hk hb hb' ht
      refine ⟨A,?_⟩
      intro p hp hs
      obtain ⟨S,hS,he⟩ := hs
      have hkh := (union_bound hk hb ht).1
      obtain ⟨T,hST,_,hT⟩ := exists_subsuperset_card_eq (subset_univ S) hS
        ((card_univ (α := I)).symm ▸ hkh)
      have hz (i : I) (hi : i ∉ T) : p i = 0 :=
        le_antisymm (le_of_not_gt (fun hh => hi (hST (he i hh)))) (hp.1 _)
      by_contra! hc
      apply ha T hT
      refine ⟨fun i => p i, ⟨fun i => hp.1 _,?_⟩, ?_⟩
      · rw [sum_coe_sort, sum_subset (subset_univ T) (fun i _ h => hz i h), hp.2]
      · intro j
        have hh : avg (fun i : T => p i) (cut T A j) = avg p (skew A j) := by
          unfold avg cut
          rw [sum_coe_sort T (fun i => p i * skew A j i)]
          exact sum_subset (subset_univ T) (fun i _ h => by rw [hz i h, zero_mul])
        exact hh.trans_le (hc j)
    · exact ⟨fun _ _ => false, fun _ hp hs => (hk (positive_support_nonempty hp k hs)).elim⟩
  obtain ⟨A,ha⟩ := hall
  refine ⟨skew A, skew_symm A, fun i => by simp [skew], ?_, ha⟩
  intro i j h
  rcases lt_or_gt_of_ne h with h | h
  · cases hA : A j i <;> simp [skew,h,h.not_gt,hA,sign]
  · cases hA : A i j <;> simp [skew,h,hA,sign]

end Lemmata.RelativeNash
