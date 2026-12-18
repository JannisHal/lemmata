module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Finner
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Weighted independent sets in a bipartite regular graph. A choice of the
left vertices leaves a free subset of the right vertices. The bound is
the bipartite case of the weighted regular-graph inequality.
-/
variable {X Y : Type} [DecidableEq X] [DecidableEq Y] [Fintype X] [Fintype Y]

omit [DecidableEq X] [Fintype X] in
lemma subset_weight (S : Finset X) (z : ℝ) :
    (∑ T ∈ S.powerset, z^T.card) = (1+z)^S.card := by
  simpa only [prod_const] using (prod_one_add (f := fun _ => z) S).symm

namespace Bipartite

def free (N : Y → Finset X) (U : Finset X) := univ.filter (fun y => U ∩ N y = ∅)

def choices (N : Y → Finset X) : Finset (Finset X × Finset Y) :=
  univ.biUnion fun U => ({U} : Finset (Finset X)) ×ˢ (free N U).powerset

lemma mem_choices {N : Y → Finset X} {U : Finset X} {V : Finset Y} :
    (U,V) ∈ choices N ↔ V ⊆ free N U := by simp [choices]

omit [DecidableEq Y] [Fintype X] in
lemma incidence (N : Y → Finset X) {k : ℕ}
    (hk : ∀ i, (univ.filter (fun j => i ∈ N j)).card = k)
    (U : Finset X) :
    (∑ j, (U ∩ N j).card) = U.card * k := by
  have he (j) : (U ∩ N j).card = ∑ i ∈ U, if i ∈ N j then 1 else 0 := by
    rw [← card_filter,filter_mem_eq_inter]
  simp only [he]
  rw [sum_comm]
  simp only [← card_filter,hk,sum_const,smul_eq_mul]

def term (z : ℝ) (k : ℕ) (U : Finset X) :=
  z^U.card * (if U = ∅ then (1+z)^k else 1)

omit [Fintype X] in
lemma term_sum (z : ℝ) (k : ℕ) (A : Finset X) (ha : A.card = k) :
    (∑ U ∈ A.powerset, term z k U) = 2*(1+z)^k-1 := by
  have ht (U : Finset X) : term z k U = z^U.card +
      (if U = ∅ then (1+z)^k-1 else 0) := by
    by_cases h : U = ∅ <;> simp [term,h]
  simp only [ht,sum_add_distrib,subset_weight,ha,sum_ite_eq']
  simp
  ring

omit [Fintype X] [DecidableEq Y] in
lemma term_product (z : ℝ) (k : ℕ) (N : Y → Finset X)
    (hk : ∀ i, (univ.filter (fun j => i ∈ N j)).card = k)
    (U : Finset X) :
    (z^U.card * (1+z)^(free N U).card)^k = ∏ j, term z k (U ∩ N j) := by
  unfold term
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,incidence N hk U,prod_ite,prod_const,
    prod_const,one_pow,mul_one,mul_pow,← pow_mul,← pow_mul,← pow_mul,mul_comm k]
  rfl

theorem independent (N : Y → Finset X) (k : ℕ) (h : 0 < k)
    (hk : ∀ i, (univ.filter (fun j => i ∈ N j)).card = k)
    (hr : ∀ j, (N j).card = k) (z : ℝ) (hz : 0 < z) :
    (∑ e ∈ choices N, z^(e.1.card + e.2.card))^k ≤
      (2*(1+z)^k-1)^Fintype.card Y := by
  let P := fun U => z^(U : Finset X).card * (1+z)^(free N U).card
  have he : (∑ e ∈ choices N, z^(e.1.card + e.2.card)) =
      ∑ U ∈ (univ : Finset X).powerset, P U := by
    have hu : (univ : Finset X).powerset = univ :=
      eq_univ_iff_forall.mpr fun _ => mem_powerset.mpr (subset_univ _)
    rw [choices,sum_biUnion,hu]
    · refine sum_congr rfl ?_
      intro U _
      simp only [sum_product,sum_singleton,pow_add,← mul_sum,subset_weight,P]
    · intro a _ b _ hab
      simp only [Function.onFun,disjoint_left,mem_product,mem_singleton]
      exact fun _ ha hb => hab (ha.1.symm.trans hb.1)
  rw [he]
  have hp (U) : 0 ≤ P U := by unfold P; positivity
  have hq (_ : Y) (U : Finset X) : 0 < term z k U := by
    unfold term
    split <;> positivity
  have hh := Holder.subsets univ N hk h P (fun _ => term z k) hp hq
    (fun U => (term_product z k N hk U).le)
  simpa only [univ_inter,fun j => term_sum z k (N j) (hr j),prod_const,card_univ] using hh

end Bipartite

end FixedHost.Rank.Paired
