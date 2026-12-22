module

public import Lemmata.TspBounds.Common.Volume

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! A uniform upper bound for the probability of mapping specified slots
into a specified set. It composes across independent slices and across
two stages even when the second allocation depends on the first. -/

noncomputable section
namespace TspCount
open Finset FixedHost.Rank
open scoped BigOperators

variable {A U V I Ω Ξ : Type} [DecidableEq V] [Fintype Ω] [Fintype Ξ] {n : ℕ}

def hit (S : Finset A) (B : Finset V) (w : A → V) : ℝ :=
  if ∀ a ∈ S, w a ∈ B then 1 else 0

lemma hit_pos (S : Finset A) (B : Finset V) (w : A → V) : 0 ≤ hit S B w := by
  unfold hit; split <;> norm_num

def Exposes (n : ℕ) (w : Ω → A → V) : Prop :=
  ∀ (S : Finset A) (B : Finset V), (𝔼 x, hit S B (w x)) ≤ ((B.card:ℝ)/n)^S.card

theorem Exposes.map [DecidableEq A] (e : U ↪ A) {w : Ω → A → V} (h : Exposes n w) :
    Exposes n (fun x u => w x (e u)) := by
  intro S B
  simpa [hit,card_image_of_injective S e.injective] using h (S.image e) B

theorem perm [Fintype A] [DecidableEq A] (hn : 0 < n) (ha : n ≤ Fintype.card A)
    (e : A ↪ V) : Exposes n (fun σ : Equiv.Perm A => fun a => e (σ a)) := by
  intro S B
  let T := univ.filter fun a => e a ∈ B
  have ht : T.card ≤ B.card :=
    card_le_card_of_injOn e (fun _ ha => (mem_filter.mp ha).2) e.injective.injOn
  have h : (𝔼 σ : Equiv.Perm A, hit S B (fun a => e (σ a))) =
      ((Packing.fits S T).card : ℝ) / Fintype.card (Equiv.Perm A) := by
    rw [Fintype.expect_eq_sum_div_card]
    congr 1
    rw [Packing.fits,card_filter,Nat.cast_sum]
    simp [hit,T,-sum_boole]
    exact sum_congr rfl fun _ _ => by split_ifs <;> rfl
  rw [h,div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
  have he := Nat.le_trans (Nat.mul_le_mul_left (Packing.fits S T).card (Nat.pow_le_pow_left ha S.card))
    (Packing.bound S T)
  rw [mul_comm ((B.card:ℝ) ^ S.card)]
  exact_mod_cast he.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ht _))

section
variable [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A]

def slice (S : Finset (I × A)) (i : I) := univ.filter fun a => (i,a) ∈ S

lemma total_slices (S : Finset (I × A)) :
    ∑ i, (slice S i).card = S.card := by
  calc
    _ = ∑ z : I × A, if z ∈ S then 1 else 0 := by
      rw [Fintype.sum_prod_type]; simp only [slice,card_filter]
    _ = _ := by rw [← card_filter]; simp

lemma hit_slices (S : Finset (I × A)) (B : Finset V) (w : I → A → V) :
    hit S B (fun z => w z.1 z.2) = ∏ i, hit (slice S i) B (w i) := by
  simp only [hit,prod_boole,mem_univ,true_implies,slice,mem_filter,true_and]
  congr 1
  exact propext (by simp)

theorem independent {w : I → Ω → A → V} (h : ∀ i, Exposes n (w i)) :
    Exposes n (fun x : I → Ω => fun z : I × A => w z.1 (x z.1) z.2) := by
  intro S B
  have he (x : I → Ω) : hit S B (fun z : I × A => w z.1 (x z.1) z.2) =
      ∏ i, hit (slice S i) B (w i (x i)) := hit_slices S B (fun i => w i (x i))
  simp_rw [he]
  rw [mean_prod (fun i y => hit (slice S i) B (w i y))]
  refine (prod_le_prod₀ (fun i _ => expect_nonneg fun _ _ => hit_pos _ _ _)
    (fun i _ => h i (slice S i) B)).trans_eq ?_
  rw [prod_pow_eq_pow_sum,total_slices]
end

section
variable [Fintype A] [DecidableEq A] [Fintype U] [DecidableEq U]

def first (S : Finset (A ⊕ U)) := univ.filter fun a => Sum.inl a ∈ S
def last (S : Finset (A ⊕ U)) := univ.filter fun u => Sum.inr u ∈ S

lemma card_split (S : Finset (A ⊕ U)) :
    (first S).card + (last S).card = S.card := by
  calc
    _ = ∑ z : A ⊕ U, if z ∈ S then 1 else 0 := by
      rw [Fintype.sum_sum_type]; simp only [first,last,card_filter]
    _ = _ := by rw [← card_filter]; simp

lemma hit_split (S : Finset (A ⊕ U)) (B : Finset V) (w : A → V) (v : U → V) :
    hit S B (Sum.elim w v) = hit (first S) B w * hit (last S) B v := by
  simp [hit,first,last,Sum.forall,ite_and]
  split_ifs <;> rfl

theorem conditional {w : Ω → A → V} {v : Ω → Ξ → U → V}
    (h : Exposes n w) (g : ∀ x, Exposes n (v x)) :
    Exposes n (fun z : Ω × Ξ => Sum.elim (w z.1) (v z.1 z.2)) := by
  intro S B
  rw [mean_pair,← card_split S,pow_add]
  simp only [hit_split,← mul_expect]
  refine le_trans (expect_le_expect (fun i _ =>
    mul_le_mul_of_nonneg_left (g i (last S) B) (hit_pos _ _ _))) ?_
  rw [← expect_mul]
  exact mul_le_mul_of_nonneg_right (h _ _) (by positivity)
end

end TspCount
