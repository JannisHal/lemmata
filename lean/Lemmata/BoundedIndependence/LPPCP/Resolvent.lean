module

public import Lemmata.BoundedIndependence.LPPCP.Difference

/-! Reverse block summation without enumerating ordered partitions. We sum the
resolvent recursion with a geometric weight on the degree. Each successive block
costs at most half the preceding energy, uniformly over its new evaluation point. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP
variable {m k : ℕ} {u : Cube m → ℝ} {s p q v H : ℝ}

private lemma convolution (f : Mask m → ℝ) (g : Mask m → Mask m → ℝ)
    (hf : ∀ B, 0 ≤ f B) (hg : ∀ B T, 0 ≤ g B T) {M : ℝ}
    (hM : ∀ B, ∑ T ∈ levels m k, g B T ≤ M) :
    ∑ S ∈ (levels m k).erase ∅, ∑ B ∈ S.powerset.erase ∅, f B * g B (S \ B) ≤
      (∑ B, f B) * M := by
  have he (S : Mask m) : S.powerset.erase ∅ = univ.filter (fun B => B ≠ ∅ ∧ B ⊆ S) := by
    ext B; simp
  simp_rw [he, sum_filter]; rw [sum_comm, sum_mul]
  apply sum_le_sum; intro B _
  rw [← sum_filter, ← mul_sum]; apply mul_le_mul_of_nonneg_left _ (hf B)
  apply le_trans _ (hM B)
  apply sum_le_sum_of_injOn (fun S => S \ B)
  · intro S hS T hT heq
    have hs := (mem_filter.mp hS).2.2
    have ht := (mem_filter.mp hT).2.2
    exact (sdiff_union_of_subset hs).symm.trans ((congrArg (· ∪ B) heq).trans (sdiff_union_of_subset ht))
  · intro T ht; obtain ⟨S,hs,rfl⟩ := mem_image.mp ht
    exact mem_levels.mpr ((card_le_card sdiff_subset).trans
      (mem_levels.mp (mem_erase.mp (mem_filter.mp hs).1).2))
  · exact fun _ _ => le_rfl
  · exact fun _ _ _ => hg _ _

def massAt (d : ℝ) (f : Cube m → ℝ) (x : Cube m) (S : Mask m) := d^S.card * diff S f x ^ 2

lemma massAt_nn {d : ℝ} (hd : 0 ≤ d) (f : Cube m → ℝ) (x : Cube m) (S : Mask m) :
    0 ≤ massAt d f x S := by unfold massAt; positivity

private lemma next_block (hs : 0 < s) (hu : ∀ x, 0 ≤ u x) (hp : 0 < p) (hp' : p ≤ 1)
    (hk : k*p ≤ 1/2) (hq : 0 ≤ q) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (x : Cube m) (S : Mask m) (hS : S ∈ (levels m k).erase ∅) :
    let d := p*q*(v/2)
    (s^2+u x)^2 * massAt d (resolvent s u) x S ≤
      v/2 * ∑ B ∈ S.powerset.erase ∅, massAt q u x B * massAt d (resolvent s u) (toggle B x) (S \ B) := by
  intro d
  obtain ⟨hne,hk'⟩ := mem_erase.mp hS
  have hsp := (mul_le_mul_of_nonneg_right (show (S.card:ℝ) ≤ k by exact_mod_cast mem_levels.mp hk') hp.le).trans hk
  have hc := subset_cs hp hp' hsp (fun B => diff B u x * diff (S \ B) (resolvent s u) (toggle B x))
  rw [← resolvent_rec hs hu hne x, mul_pow, neg_sq] at hc
  have hd : 0 ≤ d := by unfold d; positivity
  unfold massAt
  rw [mul_left_comm]
  apply le_trans (mul_le_mul_of_nonneg_left hc (pow_nonneg hd S.card))
  rw [mul_sum, mul_sum]; apply sum_le_sum; intro B hB
  obtain ⟨hb,hbs⟩ := mem_erase.mp hB
  have heb : B.card + (S \ B).card = S.card := by
    rw [add_comm, card_sdiff_add_card_eq_card (mem_powerset.mp hbs)]
  have he : d^B.card * (p⁻¹)^B.card = (q*(v/2))^B.card := by
    rw [← mul_pow]; congr 1; unfold d; field_simp
  have hvb : (v/2)^B.card ≤ v/2 := by
    simpa using pow_le_pow_of_le_one (by linarith : 0 ≤ v/2) (by linarith)
      (show 1 ≤ B.card from card_pos.mpr (nonempty_iff_ne_empty.mpr hb))
  rw [← heb, pow_add, mul_pow (diff B u x), mul_mul_mul_comm (d^B.card) _ ((p⁻¹)^B.card), he, mul_pow]
  apply le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hvb (pow_nonneg hq B.card)) (by positivity))
  exact le_of_eq (by ring)

/-- Sum of the positive-degree terms only. In contrast with a bound on each ordered
partition, the recurrence needs only one global maximizer on the cube. -/
theorem resolvent_energy (hs : 0 < s) (hu : ∀ x, 0 ≤ u x) (hp : 0 < p) (hp' : p ≤ 1)
    (hk : k*p ≤ 1/2) (hq : 0 ≤ q) (hv : 0 ≤ v) (hv' : v ≤ 1) (hH : H ≤ 1)
    (hb : ∀ x, v * ∑ B, massAt q u x B ≤ H*(s^2+u x)^2) (x : Cube m) :
    ∑ S ∈ (levels m k).erase ∅, massAt (p*q*(v/2)) (resolvent s u) x S ≤ H := by
  let d := p*q*(v/2)
  let F := fun y => massAt d (resolvent s u) y
  have hd : 0 ≤ d := by unfold d; positivity
  have hf (y S) : 0 ≤ F y S := massAt_nn hd _ _ _
  obtain ⟨z,_,hz⟩ := exists_max_image univ (fun y => ∑ S ∈ levels m k, F y S) univ_nonempty
  let M := ∑ S ∈ levels m k, F z S
  have hM : 0 ≤ M := sum_nonneg fun _ _ => hf _ _
  have hH' : 0 ≤ H := by
    have he := (mul_nonneg hv (sum_nonneg fun B _ => massAt_nn hq u x B)).trans (hb x)
    have := hu x; exact nonneg_of_mul_nonneg_left he (by positivity)
  have hc (y) : ∑ S ∈ (levels m k).erase ∅, F y S ≤ H*M/2 := by
    have hpos : 0 < s^2+u y := add_pos_of_pos_of_nonneg (by positivity) (hu _)
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hpos)
    rw [mul_sum]
    apply le_trans (sum_le_sum (next_block hs hu hp hp' hk hq hv hv' y))
    rw [← mul_sum]
    have he := convolution (k := k) (massAt q u y) (fun B => F (toggle B y))
      (massAt_nn hq _ _) (fun _ _ => hf _ _) (fun _ => hz _ (mem_univ _))
    apply le_trans (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ v/2))
    change v/2*((∑ B, massAt q u y B)*M) ≤ _
    linarith only [mul_le_mul_of_nonneg_right (hb y) hM]
  have hzero : F z ∅ ≤ 1 := by
    have hpos : 0 < s^2+u z := add_pos_of_pos_of_nonneg (by positivity) (hu _)
    simp only [F, massAt, card_empty, pow_zero, diff_empty, one_mul, resolvent]
    exact pow_le_one₀ (by positivity) ((div_le_one hpos).mpr (le_add_of_nonneg_right (hu _)))
  have hm : M ≤ 2 := by
    have he : F z ∅ + (∑ S ∈ (levels m k).erase ∅, F z S) = M := add_sum_erase _ _ (by simp)
    linarith only [he,hzero,hc z,mul_le_mul_of_nonneg_right hH hM]
  exact (hc x).trans (by linarith only [mul_le_mul_of_nonneg_left hm hH'])
end LPPCP
