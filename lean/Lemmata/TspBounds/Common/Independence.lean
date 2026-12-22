module

public import Lemmata.TspBounds.Common.Census

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Any even incidence pattern on 2k rows is confined to 3k lists.
The bound applies to mixed roles as well as color-preserving shuffles. -/
noncomputable section
namespace TspCount
open Finset FixedHost.Rank
open scoped BigOperators

abbrev Port (I : Type) := I × Fin 3
variable {I V Ω : Type} [Fintype I] [DecidableEq V] [Fintype V]
  [Fintype Ω] {L n d k : ℕ}

def labels (w : Port I → V) (i : I) := univ.image fun c => w (i,c)
def Separate (w : Port I → V) := ∀ i, Function.Injective (fun c => w (i,c))

def allAt (S : Finset I) : Finset (Port I) := S ×ˢ univ

omit [Fintype I] in
lemma all_card (S : Finset I) : (allAt S).card = S.card * 3 := by simp [allAt]

omit [Fintype I] [Fintype V] in
lemma marked {w : Port I → V} (h : Separate w) (S : Finset I) (v : V) :
    ((allAt S).filter fun z => w z = v).card =
      (S.filter fun i => v ∈ labels w i).card := by
  refine card_bij (fun z _ => z.1) ?_ ?_ ?_
  · rintro ⟨i,c⟩ hz
    obtain ⟨hi,hc⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_product.mp hi).1, mem_image.mpr ⟨c,mem_univ _,hc⟩⟩
  · rintro ⟨i,c⟩ ha ⟨j,b⟩ hb (rfl : i = j)
    exact Prod.ext rfl (h _ ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm))
  · intro i hi
    obtain ⟨hs,hm⟩ := mem_filter.mp hi
    obtain ⟨c,_,he⟩ := mem_image.mp hm
    exact ⟨(i,c),mem_filter.mpr ⟨mem_product.mpr ⟨hs,mem_univ _⟩,he⟩,rfl⟩

def narrow (w : Port I → V) (k : ℕ) :=
  ∑ S ∈ (univ : Finset I).powersetCard (2*k),
    ∑ B ∈ (univ : Finset V).powersetCard (3*k), hit (allAt S) B w

def risk (w : Port I → V) (d : ℕ) := ∑ i ∈ range d, narrow w (i+1)

lemma narrow_nn (w : Port I → V) (k : ℕ) : 0 ≤ narrow w k :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => hit_pos _ _ _

lemma risk_nn (w : Port I → V) (d : ℕ) : 0 ≤ risk w d :=
  sum_nonneg fun _ _ => narrow_nn _ _

lemma risk_estimate {w : Ω → Port I → V} (h : Exposes n w) (hn : 0 < n)
    (hi : Fintype.card I = L*n) (hv : Fintype.card V = 3*n) (hd : multiplier L*d ≤ n) :
    (𝔼 x, risk (w x) d) ≤ 1/15 := by
  simp only [risk,narrow,expect_sum_comm]
  refine le_trans (sum_le_sum ?_) (series d)
  intro j hj
  let k := j+1
  have hk : multiplier L*k ≤ n := (Nat.mul_le_mul_left _ (mem_range.mp hj)).trans hd
  refine le_trans ?_ (census hn hk)
  rw [← hi,← hv,← card_univ (α := I),← card_univ (α := V),
    ← card_powersetCard,← card_powersetCard]
  refine upperSum _ _ ?_
  intro S hs
  refine upperSum _ _ ?_
  intro B hb
  refine (h _ _).trans_eq ?_
  rw [(mem_powersetCard.mp hb).2,all_card,(mem_powersetCard.mp hs).2]
  congr 1
  omega

lemma enclosure {J : Type} (S : Finset J) (w : J → V)
    (h : ∀ v, Even (S.filter (fun j => w j = v)).card)
    (hs : S.card = 2*k) (hk : k ≤ Fintype.card V) :
    ∃ B : Finset V, B.card = k ∧ ∀ j ∈ S, w j ∈ B := by
  have hc : 2 * (S.image w).card ≤ S.card := by
    calc
      _ = ∑ _v ∈ S.image w, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ S.image w, (S.filter fun j => w j = v).card := by
        refine sum_le_sum fun v hv => ?_
        obtain ⟨j,hj,hjv⟩ := mem_image.mp hv
        have hpos : 0 < (S.filter fun j => w j = v).card :=
          card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,hjv⟩⟩
        obtain ⟨a,ha⟩ := h v
        omega
      _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter]; apply card_filter_le
  obtain ⟨B,hB,_,hB'⟩ := exists_subsuperset_card_eq (subset_univ (S.image w))
    (show (S.image w).card ≤ k by omega) (by simpa using hk)
  exact ⟨B,hB',fun j hj => hB (mem_image_of_mem _ hj)⟩

theorem independentTo {w : Port I → V} (h : Separate w) (hd : 3*d ≤ Fintype.card V)
    (hr : risk w d < 1) : IndependentTo (labels w) (2*d) := by
  intro S hne hs
  by_contra! hbad
  have he (v : V) : Even ((allAt S).filter fun z => w z = v).card := by
    rw [marked h]
    exact Nat.not_odd_iff_even.mp (hbad v)
  have ht := Finset.even_sum (s := univ) _ (fun v _ => he v)
  rw [sum_card_fiberwise_eq_card_filter,filter_eq_self.mpr (by simp),all_card] at ht
  obtain ⟨a,ha⟩ := ht
  have hp := card_pos.mpr (nonempty_iff_ne_empty.mpr hne)
  let j := S.card / 2 - 1
  have hk : S.card = 2*(j+1) := by unfold j; omega
  obtain ⟨B,hB,hf⟩ := enclosure (allAt S) w he
    (k := 3*(j+1)) (by rw [all_card]; omega) (by omega)
  have hv : hit (allAt S) B w = 1 := ite_eq_left hf
  have hc : 1 ≤ narrow w (j+1) := by
    unfold narrow
    refine le_trans ?_ (single_le_sum (f := fun S =>
      ∑ B ∈ (univ : Finset V).powersetCard (3*(j+1)), hit (allAt S) B w)
      (fun _ _ => sum_nonneg fun _ _ => hit_pos _ _ _)
      (mem_powersetCard.mpr ⟨subset_univ S,hk⟩))
    exact hv.ge.trans (single_le_sum (f := fun C => hit (allAt S) C w)
      (fun _ _ => hit_pos _ _ _) (mem_powersetCard.mpr ⟨subset_univ B,hB⟩))
  exact hr.not_ge (hc.trans (single_le_sum (f := fun i => narrow w (i+1))
    (fun _ _ => narrow_nn _ _) (mem_range.mpr (by omega : j < d))))

end TspCount
