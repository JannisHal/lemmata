module

public import Lemmata.BoundedIndependence.FixedHost.Local.Exponential
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
A finite form of the generalized Hölder inequality. Each bit appears
in exactly k factors. The sums are over subsets with counting measure.
We keep the kth powers throughout to avoid choosing fractional powers
of the individual factors.
-/

namespace Holder
variable {X Y : Type} {k : ℕ}

lemma product_mean (T : Finset Y) (hk : T.card = k) (h : 0 < k)
    (f : Y → ℝ) (hf : ∀ j ∈ T, 0 ≤ f j) :
    (∏ j ∈ T, f j) ≤ ((∑ j ∈ T, f j) / k)^k := by
  have he := Real.geom_mean_le_arith_mean T (fun _ => 1) f
    (by intros; norm_num) (by simp [hk,h]) hf
  simp only [Real.rpow_one, sum_const, nsmul_eq_mul, mul_one, one_mul,hk] at he
  have hnn := prod_nonneg hf
  have hh := pow_le_pow_left₀ (Real.rpow_nonneg hnn _) he k
  rwa [Real.rpow_inv_natCast_pow hnn h.ne'] at hh

lemma ratio (T : Finset Y) (hk : T.card = k) (h : 0 < k)
    (f g : Y → ℝ) (hf : ∀ j ∈ T, 0 < f j) (hg : ∀ j ∈ T, 0 < g j)
    {p a w : ℝ} (hw : 0 ≤ w) (hp : p^k ≤ (∏ j ∈ T, f j) * w)
    (ha : a*((∑ j ∈ T, f j / (f j + g j)) / k) ≤ p) (ha' : 0 ≤ a) :
    a^k ≤ (∏ j ∈ T, (f j + g j)) * w := by
  let r := fun j => f j / (f j + g j)
  let t := (∑ j ∈ T, r j) / k
  have hr : ∀ j ∈ T, 0 < r j := fun j hj => div_pos (hf j hj)
    (add_pos (hf j hj) (hg j hj))
  have ht : 0 < t := div_pos (sum_pos hr (card_pos.mp (by omega))) (by positivity)
  have he : (∏ j ∈ T, f j) ≤ t^k * ∏ j ∈ T, (f j + g j) := by
    have hh := product_mean T hk h r (fun j hj => (hr j hj).le)
    unfold r at hh
    rw [prod_div_distrib] at hh
    exact (div_le_iff₀ (prod_pos (fun j hj => add_pos (hf j hj) (hg j hj)))).mp hh
  apply le_of_mul_le_mul_left _ (pow_pos ht k)
  rw [← mul_pow, mul_comm t a, ← mul_assoc]
  exact ((pow_le_pow_left₀ (mul_nonneg ha' ht.le) ha k).trans hp).trans
    (mul_le_mul_of_nonneg_right he hw)

theorem two (T : Finset Y) (hk : T.card = k) (h : 0 < k)
    (f g : Y → ℝ) (hf : ∀ j ∈ T, 0 < f j) (hg : ∀ j ∈ T, 0 < g j)
    {p q w : ℝ} (hw : 0 ≤ w) (hp : p^k ≤ (∏ j ∈ T, f j) * w)
    (hq : q^k ≤ (∏ j ∈ T, g j) * w) (hn : 0 ≤ p+q) :
    (p+q)^k ≤ (∏ j ∈ T, (f j + g j)) * w := by
  let a := (∑ j ∈ T, f j / (f j + g j)) / k
  let b := (∑ j ∈ T, g j / (g j + f j)) / k
  have he : a + b = 1 := by
    unfold a b
    rw [← add_div,← sum_add_distrib]
    have hh : ∀ j ∈ T, f j/(f j+g j) + g j/(g j+f j) = 1 := fun j hj => by
      rw [add_comm (g j), ← add_div,div_self (add_pos (hf j hj) (hg j hj)).ne']
    rw [sum_congr rfl hh,sum_const,nsmul_eq_mul,mul_one,hk,div_self (by positivity)]
  by_cases ha : (p+q)*a ≤ p
  · exact ratio T hk h f g hf hg hw hp ha hn
  · have hb : (p+q)*b ≤ q := by linarith [congrArg ((p+q)*·) he]
    simpa only [add_comm (g _) (f _)] using ratio T hk h g f hg hf hw hq hb hn

end Holder

namespace Holder
variable {X Y : Type} [DecidableEq X] [Fintype Y] {k : ℕ}

lemma split (p : Y → Prop) [DecidablePred p]
    (hk : (univ.filter p).card = k) (h : 0 < k)
    (f g : Y → ℝ) (hf : ∀ j, 0 < f j) (hg : ∀ j, 0 < g j)
    (he : ∀ j, ¬p j → g j = f j)
    {a b : ℝ} (ha : a^k ≤ ∏ j, f j) (hb : b^k ≤ ∏ j, g j) (hn : 0 ≤ a+b) :
    (a+b)^k ≤ ∏ j, (if p j then f j + g j else f j) := by
  let T := univ.filter p
  let D := univ.filter (fun j => ¬p j)
  have he' : (∏ j ∈ D, g j) = ∏ j ∈ D, f j :=
    prod_congr rfl fun j hj => he j (mem_filter.mp hj).2
  rw [← prod_filter_mul_prod_filter_not univ p f] at ha
  rw [← prod_filter_mul_prod_filter_not univ p g,he'] at hb
  rw [← prod_filter_mul_prod_filter_not univ p]
  refine le_trans (two T hk h f g (fun j _ => hf j) (fun j _ => hg j)
    (prod_nonneg fun j _ => (hf j).le) ha hb hn) (le_of_eq ?_)
  exact congrArg₂ (· * ·)
    (prod_congr rfl fun j hj => (ite_eq_left (mem_filter.mp hj).2).symm)
    (prod_congr rfl fun j hj => (ite_eq_right (mem_filter.mp hj).2).symm)

/-- Each input occurs in exactly k factor scopes. -/
theorem subsets (A : Finset X) (N : Y → Finset X)
    (hk : ∀ i, (univ.filter (fun j => i ∈ N j)).card = k) (h : 0 < k)
    (P : Finset X → ℝ) (Q : Y → Finset X → ℝ)
    (hp : ∀ U, 0 ≤ P U) (hq : ∀ j U, 0 < Q j U)
    (hle : ∀ U, (P U)^k ≤ ∏ j, Q j (U ∩ N j)) :
    (∑ U ∈ A.powerset, P U)^k ≤
      ∏ j, ∑ U ∈ (A ∩ N j).powerset, Q j U := by
  induction A using Finset.induction_on generalizing P Q with
  | empty => simpa using hle ∅
  | @insert a A ha ih =>
    let L := fun (j : Y) (U : Finset X) => if a ∈ N j then insert a U else U
    let Q' := fun (j : Y) (U : Finset X) => Q j (L j U)
    have hq' : ∀ j U, 0 < Q' j U := fun _ _ => hq _ _
    have hl : ∀ U : Finset X, P (insert a U)^k ≤ ∏ j, Q' j (U ∩ N j) := by
      intro U
      refine (hle (insert a U)).trans (le_of_eq (prod_congr rfl ?_))
      intro j _
      unfold Q' L
      by_cases hj : a ∈ N j
      · rw [insert_inter_of_mem hj,ite_eq_left hj]
      · rw [insert_inter_of_notMem hj,ite_eq_right hj]
    let f := fun j => ∑ U ∈ (A ∩ N j).powerset, Q j U
    let g := fun j => ∑ U ∈ (A ∩ N j).powerset, Q' j U
    have hf : ∀ j, 0 < f j := fun j => sum_pos (fun _ _ => hq j _)
      ⟨∅,by simp⟩
    have hg : ∀ j, 0 < g j := fun j => sum_pos (fun _ _ => hq' j _)
      ⟨∅,by simp⟩
    have he : ∀ j, a ∉ N j → g j = f j := fun j hj => by simp [g,f,Q',L,hj]
    rw [sum_powerset_insert ha]
    refine le_trans (split (fun j => a ∈ N j) (hk a) h f g hf hg he
      (ih P Q hp hq hle)
      (ih (fun U => P (insert a U)) Q' (fun _ => hp _) hq' hl)
      (add_nonneg (sum_nonneg (fun _ _ => hp _)) (sum_nonneg (fun _ _ => hp _))))
      (le_of_eq (prod_congr rfl ?_))
    intro j _
    by_cases hj : a ∈ N j
    · rw [insert_inter_of_mem hj, sum_powerset_insert
        (show a ∉ A ∩ N j by simp [ha])]
      simp only [hj,ite_true,f,g,Q',L]
    · rw [insert_inter_of_notMem hj,ite_eq_right hj]

end Holder

end FixedHost.Rank.Paired
