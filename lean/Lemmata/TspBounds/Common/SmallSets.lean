module

public import Lemmata.TspBounds.Common.Independence

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A short cycle can be detected without choosing an orientation or
a starting point. On a set of k visited rows, two incidences per row
are confined to at most k lists. Count these witnesses before choosing
the input. The resulting bound is uniform over all cycle decompositions. -/

noncomputable section
namespace TspCount
open Finset FixedHost.Rank
open scoped BigOperators

variable {I V Ω : Type} [Fintype I] [DecidableEq V] [Fintype V]
  [Fintype Ω] {L n K : ℕ}

def Dense (w : Port I → V) (S : Finset I) : Prop :=
  ∃ A ⊆ allAt S, A.card = 2*S.card ∧ (A.image w).card ≤ S.card

def toll (w : Port I → V) (S : Finset I) :=
  ∑ B ∈ (univ : Finset V).powersetCard S.card,
    ∑ A ∈ (allAt S).powersetCard (2*S.card), hit A B w

def small (w : Port I → V) (K : ℕ) :=
  ∑ k ∈ range (K+1), ∑ S ∈ (univ : Finset I).powersetCard k, toll w S

def reserve (L K : ℕ) := ∑ k ∈ range (K+1), constant L k

omit [Fintype I] in
lemma toll_nn (w : Port I → V) (S : Finset I) : 0 ≤ toll w S :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => hit_pos _ _ _

lemma small_nn (w : Port I → V) (K : ℕ) : 0 ≤ small w K :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => toll_nn _ _

omit [Fintype I] in
lemma dense_toll {w : Port I → V} {S : Finset I} (hv : S.card ≤ Fintype.card V)
    (h : Dense w S) : 1 ≤ toll w S := by
  obtain ⟨A,hA,hc,h⟩ := h
  obtain ⟨B,hB,_,hb⟩ := exists_subsuperset_card_eq (subset_univ (A.image w)) h (by simpa using hv)
  have he : hit A B w = 1 := ite_eq_left (fun i hi => hB (mem_image_of_mem _ hi))
  refine le_trans ?_ (single_le_sum (f := fun b =>
    ∑ a ∈ (allAt S).powersetCard (2*S.card), hit a b w)
    (fun _ _ => sum_nonneg fun _ _ => hit_pos _ _ _)
    (mem_powersetCard.mpr ⟨subset_univ B,hb⟩))
  exact he.ge.trans (single_le_sum (f := fun a => hit a B w)
    (fun _ _ => hit_pos _ _ _) (mem_powersetCard.mpr ⟨hA,hc⟩))

lemma small_bound {w : Ω → Port I → V} (h : Exposes n w) (hn : 0 < n)
    (hi : Fintype.card I = L*n) (hv : Fintype.card V = 3*n) (K : ℕ) :
    (𝔼 x, small (w x) K) ≤ reserve L K := by
  simp only [small,toll,expect_sum_comm,reserve,Nat.cast_sum]
  apply sum_le_sum
  intro k _
  refine le_trans ?_ (dense_count L k hn)
  rw [← hi,← hv,← card_univ (α := I),← card_univ (α := V),
    ← card_powersetCard,← card_powersetCard]
  refine upperSum _ _ ?_
  intro S hs
  rw [(mem_powersetCard.mp hs).2]
  refine upperSum _ _ ?_
  intro B hb
  refine le_trans (upperSum _ _ (c := ((k:ℝ)/n)^(2*k)) ?_) ?_
  · intro A ha
    refine (h A B).trans_eq ?_
    rw [(mem_powersetCard.mp hb).2,(mem_powersetCard.mp ha).2]
  · apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [card_powersetCard,all_card,(mem_powersetCard.mp hs).2]
    exact_mod_cast Nat.choose_le_two_pow (k*3) (2*k)

variable [DecidableEq I]

omit [DecidableEq I] in
lemma total_small (w : Port I → V) (K : ℕ) :
    small w K = ∑ S ∈ (univ : Finset I).powerset with S.card ≤ K, toll w S := by
  unfold small
  rw [← sum_fiberwise_of_maps_to (g := fun S : Finset I => S.card)
    (s := ((univ : Finset I).powerset.filter fun S => S.card ≤ K)) (t := range (K+1))
    (fun S h => mem_range.mpr (Nat.lt_succ_iff.mpr (mem_filter.mp h).2))]
  apply sum_congr rfl
  intro k hk
  apply sum_congr _ (fun _ _ => rfl)
  ext S
  simp only [mem_powersetCard,mem_filter,mem_powerset,subset_univ,true_and]
  have := mem_range.mp hk
  omega

lemma sum_disjoint {J : Type} [Fintype J] (S : J → Finset I)
    (h : ∀ i j x, x ∈ S i → x ∈ S j → i = j) :
    (∑ j, (S j).card) ≤ Fintype.card I := by
  have he : ∀ i ∈ (univ : Finset J), ∀ j ∈ (univ : Finset J), i ≠ j → Disjoint (S i) (S j) :=
    fun i _ j _ hn => disjoint_left.mpr fun x hx hy => hn (h i j x hx hy)
  rw [← card_biUnion (s := univ) (t := S) he]
  exact card_le_univ _

theorem count_dense {J : Type} [Fintype J] (w : Port I → V) (S : J → Finset I)
    (hn : ∀ j, (S j).Nonempty) (hd : ∀ i j x, x ∈ S i → x ∈ S j → i = j)
    (hc : ∀ j, Dense w (S j)) (hv : K ≤ Fintype.card V) :
    (K:ℝ)*Fintype.card J ≤ Fintype.card I + K*small w K := by
  let R := univ.filter fun j => (S j).card ≤ K
  have hi : Function.Injective S := by
    intro i j h
    obtain ⟨x,hx⟩ := hn i
    exact hd i j x hx (h ▸ hx)
  have hR : (R.card:ℝ) ≤ small w K := by
    rw [total_small,← card_image_of_injective R hi]
    calc
      _ = ∑ _s ∈ R.image S, (1:ℝ) := by simp
      _ ≤ ∑ s ∈ R.image S, toll w s := by
        apply sum_le_sum
        intro s hs
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
        exact dense_toll ((mem_filter.mp hj).2.trans hv) (hc j)
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => toll_nn _ _)
        intro s hs
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hs
        exact mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),(mem_filter.mp hj).2⟩
  have hJ : K*Fintype.card J ≤ Fintype.card I + K*R.card := by
    calc
      _ = ∑ _j : J, K := by simp [mul_comm]
      _ ≤ ∑ j : J, ((S j).card + if (S j).card ≤ K then K else 0) := by
        exact sum_le_sum fun j _ => by split <;> omega
      _ ≤ _ := by
        rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_comm _ K]
        exact Nat.add_le_add_right (sum_disjoint S hd) _
  exact le_trans (by exact_mod_cast hJ : (K:ℝ)*Fintype.card J ≤ Fintype.card I + (K:ℝ)*R.card)
    (by gcongr)

end TspCount
