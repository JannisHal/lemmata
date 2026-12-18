module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Universal
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open Real (exp log)

/-! A regular fixed system with a subcube of nearest words and a
uniform price for every translate. -/

variable {L n : ℕ} {κ δ : ℝ}

structure GoodHost (L n : ℕ) (κ δ : ℝ)
    (S : Fin (L*n) → Finset (Fin (3*n))) (D : Finset (Fin (L*n))) : Prop where
  large : 72 ≤ L*n
  triple : ∀ i, (S i).card = 3
  regular : ∀ v, (univ.filter fun i => v ∈ S i).card = L
  parts : ∃ ω, S = Draw.row ω
  simple : Function.Injective S
  independent : ∃ d : ℕ, κ*↑(L*n) ≤ (d:ℝ) ∧ IndependentTo S (2*d)
  far : δ*↑(L*n) < (D.card:ℝ)
  nearest : ∀ T ⊆ D, Distance S (word T) T.card
  prices : ∀ b, ∀ η : ℝ, 0 ≤ η → η ≤ 1 → Hard S b η (price κ ↑(L*n) η)

lemma quotient_lower {A : ℕ} (hA : 0 < A) (hn : A ≤ n) : n ≤ 2*A*(n/A) := by
  have he : 1 ≤ n / A := (Nat.le_div_iff_mul_le hA).mpr (by simpa)
  have hl := Nat.mul_le_mul_left A he
  rw [mul_one] at hl
  rw [mul_assoc]
  have := Nat.mod_lt n hA
  have := Nat.div_add_mod n A
  omega

def density (L : ℕ) := 1 / (((2*(1024*L^2)*L : ℕ):ℝ))

lemma density_pos (hL : 0 < L) : 0 < density L := by
  unfold density
  positivity

lemma density_lower (hL : 0 < L) (hn : 1024*L^2 ≤ n) :
    density L * ↑(L*n) ≤ ((n/(1024*L^2):ℕ):ℝ) := by
  rw [density,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity)]
  have he := Nat.mul_le_mul_left L (quotient_lower (by positivity) hn)
  rw [mul_left_comm] at he
  rw [mul_comm _ ((2*(1024*L^2)*L:ℕ):ℝ),Nat.cast_mul _ L,mul_assoc]
  exact_mod_cast he

lemma host_at_size (hL : 0 < L) (hu : 0 < 1/2 - δ)
    (hdeg : 3 < (1/2-δ)^2*L) (hn : 1024*L^2 ≤ n) :
    ∃ S D, GoodHost L n (density L) δ S D := by
  let d := n / (1024*L^2)
  have hn' : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hsize : 72 ≤ L*n := by
    have := Nat.le_mul_of_pos_left n hL
    have : 0 < L^2 := by positivity
    omega
  have hd : 1 ≤ d := (Nat.le_div_iff_mul_le (by positivity)).mpr (by simpa)
  obtain ⟨S,h3,hr,hp,hi⟩ := regular_supply hL hn' (Nat.mul_div_le n (1024*L^2))
  have hs : (Fintype.card (Fin (3*n)):ℝ) < (1/2-δ)^2 * Fintype.card (Fin (L*n)) := by
    simp only [Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,← mul_assoc]
    exact mul_lt_mul_of_pos_right hdeg (by positivity)
  obtain ⟨b,hb⟩ := Far.exists_far S hu hs
  obtain ⟨D,hD,ha⟩ := nearest_set S b
  have hh := density_lower hL hn
  refine ⟨S,D,hsize,h3,hr,hp,independent_injective hi (by omega),⟨d,hh,hi⟩,?_,ha,?_⟩
  · obtain ⟨y,hy⟩ := hD.2
    simpa only [hy,Fintype.card_fin,sub_sub_cancel] using hb y
  · intro b η hη hη'
    let _ : Nonempty (Fin (L*n)) := ⟨⟨0,by omega⟩⟩
    rw [← Fintype.card_fin (L*n)] at hsize hh
    simpa only [Fintype.card_fin] using universal_lp hsize (density_pos hL) hh hi hη hη' b

theorem simultaneous (δ : ℝ) (hu : δ < 1/2) :
    ∃ L : ℕ, 0 < L ∧ ∃ κ : ℝ, 0 < κ ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∃ S D, GoodHost L n κ δ S D := by
  have hu' := sub_pos.mpr hu
  obtain ⟨L,hL⟩ := exists_nat_gt (3/(1/2-δ)^2)
  have hL' : 0 < L := by
    have hh : (0:ℝ) < L := lt_trans (by positivity) hL
    exact_mod_cast hh
  rw [div_lt_iff₀ (by positivity),mul_comm] at hL
  exact ⟨L,hL',density L,density_pos hL',1024*L^2,fun _ => host_at_size hL' hu' hL⟩

/-- Feasibility is genuine. The full nonnegative orthant with one ray per
assignment realizes every nonnegative table. -/
def orthant {X Y : Type} [DecidableEq Y] [Fintype Y] (M : X → Y → ℝ)
    (h : ∀ x y, 0 ≤ M x y) : AffineLP M (Y → ℝ) Y where
  H y := ⟨LinearMap.proj y,0⟩
  point y := Pi.single y 1
  objective x := ⟨weighted (M x),0⟩
  feasible := by
    intro y i
    by_cases hi : i = y <;> simp [Form.atPt,hi]
  exact_on := by
    intro x y
    simp [Form.atPt,weighted_one]
  valid := by
    intro x p hp
    change 0 ≤ weighted (M x) p + 0
    rw [add_zero]
    refine sum_nonneg fun y _ => mul_nonneg ?_ (h x y)
    simpa [Form.atPt] using hp y

variable {S : Fin (L*n) → Finset (Fin (3*n))} {D : Finset (Fin (L*n))}

/-- For all distances on this host up to the exhibited radius, find
one target good simultaneously for every meaningful shift. -/
theorem GoodHost.at_radius (g : GoodHost L n κ δ S D) {e : ℕ} (he : e ≤ D.card) :
    ∃ T ⊆ D, T.card = e ∧ Distance S (word T) e ∧
      ∀ η : ℝ, 0 ≤ η → η * ↑(L*n) ≤ e →
        Nonempty (AffineLP (crossSlack S (word T) η) (Cube (Fin (3*n)) → ℝ) (Cube (Fin (3*n)))) ∧
        Hard S (word T) η (price κ ↑(L*n) η) := by
  obtain ⟨T,hT,ht⟩ := exists_subset_card_eq he
  have hh := g.nearest T hT
  rw [ht] at hh
  refine ⟨T,hT,ht,hh,?_⟩
  intro η hη hη'
  have hm := g.large
  let _ : Nonempty (Fin (L*n)) := ⟨⟨0,by omega⟩⟩
  have hs : η * Fintype.card (Fin (L*n)) ≤ e := by simpa using hη'
  refine ⟨⟨orthant _ (valid hh hs)⟩,g.prices _ _ hη ?_⟩
  have he' : e ≤ Fintype.card (Fin (L*n)) := he.trans (card_le_univ D)
  refine le_of_mul_le_mul_right ?_ (by exact_mod_cast Fintype.card_pos (α := Fin (L*n)) :
    0 < (Fintype.card (Fin (L*n)):ℝ))
  rw [one_mul]
  exact hs.trans (by exact_mod_cast he')

end FixedHost.Rank
