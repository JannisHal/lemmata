module

public import Lemmata.BoundedIndependence.LPPCP.Bernoulli

/-! A precision profile for strong reductions. Both the approximation and its
nonnegative excess have short factorizations. We use the elementary exponential
moment from `Bernoulli`, rather than the sharper Hoeffding exponent. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset Real
namespace LPPCP
variable {X Y J : Type} [Fintype J] {k p a b : ℕ}

lemma Law.iid_separate (μ : Law J) (f : Fin k → J → ℝ) :
    (μ.iid k).avg (fun z => ∏ i, f i (z i)) = ∏ i, μ.avg (f i) := by
  unfold Law.avg Law.iid
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i j => μ.w j * f i j)]

lemma Law.iid_marginal (μ : Law J) (i : Fin k) (f : J → ℝ) :
    (μ.iid k).avg (fun z => f (z i)) = μ.avg f := by
  have h := μ.iid_separate (fun j => if j = i then f else fun _ => 1)
  simpa only [ite_apply, apply_ite (Law.avg μ), Law.const, prod_ite_eq', mem_univ, ite_true] using h

namespace Frontier
private def coin (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) : Law Bool where
  w t := if t then q else 1-q
  nonneg t := by cases t <;> simp [hq.1,hq.2]
  mass := by simp

private lemma mean (q : ℝ) (hq : 0 ≤ q ∧ q ≤ 1) : (coin q hq).avg val = q := by
  simp [Law.avg,coin,val]

private def plus (c : ℝ) (z : Cube k) := max (wt z / k - c) 0
private def minus (c : ℝ) (z : Cube k) := max (c - wt z / k) 0

private lemma clipping (hk : 0 < k) {q c g : ℝ} (hq : 0 ≤ q ∧ q ≤ 1) (hc : c ≤ 1)
    (hg : 0 < g) (hs : g ≤ q-c) :
    let μ := (coin q hq).iid k
    μ.avg (plus c) = (q-c) + μ.avg (minus c) ∧
      0 ≤ μ.avg (minus c) ∧ μ.avg (minus c) ≤ exp (k * (-(g^2)/8)) := by
  intro μ
  have hm : μ.avg (fun z => wt z / k) = q := by
    simp only [wt,div_eq_mul_inv,Law.mul,Law.sum,μ,Law.iid_marginal _ _ val,mean,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have he (z : Cube k) : plus c z = (wt z / k - c) + minus c z := by
    unfold plus minus; rcases le_total (wt z / k) c with h|h
    · rw [max_eq_right (by linarith),max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith),max_eq_right (by linarith)]; ring
  refine ⟨by simp only [funext he,Law.add,Law.sub,hm,Law.const], μ.pos (fun _ => le_max_right ..),?_⟩
  apply le_trans (b := μ.avg (penalty id (-g/4) c))
  · apply μ.mono; intro z
    apply max_le _ (exp_pos _).le
    by_cases hz : wt z / k ≤ c
    · have h₁ : 0 ≤ wt z / k := div_nonneg (sum_nonneg fun _ _ => val_nn _) (by positivity)
      apply le_trans (by linarith only [hc,h₁] : c - wt z / k ≤ 1)
      apply one_le_exp_iff.mpr
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith)
        (sub_nonpos.mpr (by simpa [wt,mul_comm] using (div_le_iff₀ (by positivity)).mp hz))
    · exact le_trans (by linarith : c - wt z / k ≤ 0) (exp_pos _).le
  · apply penalty_bound _ _ _ (by linarith)
    change -g/4 * ((coin q hq).avg val - c) + 2*(-g/4)^2 * (coin q hq).avg val ≤ _
    rw [mean]; nlinarith only [mul_le_mul_of_nonneg_left hs hg.le,
      mul_le_mul_of_nonneg_left hq.2 (sq_nonneg g)]

private lemma prod_rank (F : Fin k → X → Y → ℝ) (h : ∀ i, RankLE (F i) p) (s : Finset (Fin k)) :
    RankLE (fun x y => ∏ i ∈ s, F i x y) (p^s.card) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,card_empty,pow_zero]; exact RankLE.const zero_le_one
  | @insert i s hi ih => simp only [prod_insert hi,card_insert_of_notMem hi,pow_succ']; exact (h i).mul ih

private lemma avg_rank {F : X → Y → ℝ} (hF : ∀ x y, 0 ≤ F x y ∧ F x y ≤ 1)
    (hp : RankLE F p) (hp' : RankLE (fun x y => 1 - F x y) p)
    (f : X → Cube k → ℝ) (hf : ∀ x z, 0 ≤ f x z) :
    RankLE (fun x y => ((coin (F x y) (hF x y)).iid k).avg (f x)) (2^k * p^k) := by
  let w := fun z : Cube k => fun i x y => if z i then F x y else 1-F x y
  have hw (z : Cube k) (i) : RankLE (w z i) p := by unfold w; cases z i; exact hp'; exact hp
  have hs (z : Cube k) : RankLE (fun x y => (∏ i, w z i x y) * f x z) (p^k) := by
    have H := (prod_rank _ (hw z) univ).mul
      (RankLE.one (fun x => f x z) (fun _ : Y => 1) (fun x => hf x z) (by simp))
    simpa using H
  have H := RankLE.sum univ (fun z x y => (∏ i, w z i x y) * f x z) (fun _ => p^k) (fun z _ => hs z)
  simpa [Law.avg, Law.iid, coin, w] using H

/-- Every strong compiler has a full precision profile. `E` is the excess, not
an arbitrary unsigned error. The rank bounds have logarithm linear in `k`. -/
theorem precision {F P R S : X → Y → ℝ} {c : X → ℝ} {g : ℝ}
    (hk : 0 < k) (hg : 0 < g) (hF : ∀ x y, 0 ≤ F x y ∧ F x y ≤ 1) (hc : ∀ x, c x ≤ 1)
    (hs : ∀ x y, g ≤ F x y - c x) (hP : RankLE P a) (hR : RankLE R b)
    (hp : RankLE F p) (hp' : RankLE (fun x y => 1-F x y) p)
    (hid : ∀ x y, S x y = P x y * (F x y - c x) + R x y) :
    ∃ E : X → Y → ℝ, RankLE E (a*(2^k*p^k)) ∧
      RankLE (fun x y => S x y + E x y) (a*(2^k*p^k)+b) ∧
      ∀ x y, 0 ≤ E x y ∧ g * E x y ≤ exp (k * (-(g^2)/8)) * S x y := by
  have nn {T : X → Y → ℝ} {r : ℕ} (ht : RankLE T r) (x y) : 0 ≤ T x y := by
    obtain ⟨I,_,_,⟨D⟩⟩ := ht; rw [D.expand]
    exact sum_nonneg fun i _ => mul_nonneg (D.left_nn i x) (D.right_nn i y)
  let μ := fun x y => (coin (F x y) (hF x y)).iid k
  let E := fun x y => P x y * (μ x y).avg (minus (c x))
  have he (x y) := clipping hk (hF x y) (hc x) hg (hs x y)
  refine ⟨E,hP.mul (avg_rank hF hp hp' (fun x => minus (c x)) (fun _ _ => le_max_right ..)),?_,?_⟩
  · convert (hP.mul (avg_rank hF hp hp' (fun x => plus (c x)) (fun _ _ => le_max_right ..))).add hR using 1
    funext x y; unfold E μ; rw [hid,(he x y).1]; ring
  · intro x y
    have hu := nn hP x y
    refine ⟨mul_nonneg hu (he x y).2.1,?_⟩
    have h₁ : g * P x y ≤ S x y := by rw [hid]; nlinarith [nn hR x y,hs x y]
    rw [show g * E x y = (μ x y).avg (minus (c x)) * (g * P x y) by unfold E; ring]
    exact mul_le_mul (he x y).2.2 h₁ (by positivity) (exp_pos _).le
end Frontier
end LPPCP
