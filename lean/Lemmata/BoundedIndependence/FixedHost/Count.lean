module

public import Lemmata.BoundedIndependence.FixedHost.Strips
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! A counting proof with integer weights only. The polynomial evaluated here
    counts changes on a path. We choose a missing target and prove that its
    entire translate by the assignment code is missing as well. -/
namespace FixedHost
open Finset

def prepend (b : Bool) : List Bool ↪ List Bool :=
  ⟨List.cons b, fun _ _ h => (List.cons.inj h).2⟩

@[simp] lemma prepend_apply (b : Bool) (x : List Bool) : prepend b x = b :: x := rfl

def strings : ℕ → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (strings n).map (prepend false) ∪ (strings n).map (prepend true)

lemma mem_strings (l : List Bool) (n : ℕ) : l ∈ strings n ↔ l.length = n := by
  induction n generalizing l with
  | zero => simp [strings]
  | succ n ih =>
    cases l with
    | nil => simp [strings]
    | cons b l => cases b <;> simp [strings,ih]

lemma tv_length (l : List Bool) : tv l ≤ l.length := by
  induction l with
  | nil => simp [tv]
  | cons a l ih =>
    cases l with
    | nil => simp [tv]
    | cons b t =>
      rw [tv,List.length_cons]
      unfold mismatch
      split <;> omega

def wt (k : ℕ) (l : List Bool) := k^(l.length-tv l)

lemma wt_cons (k : ℕ) {l : List Bool} (hl : l ≠ []) :
    wt k (false :: l) + wt k (true :: l) = (k+1) * wt k l := by
  cases l with
  | nil => contradiction
  | cons b l =>
    have h := tv_length (b :: l)
    have h1 : (b :: l).length + 1 - tv (b :: l) =
        (b :: l).length - tv (b :: l) + 1 := by omega
    have h2 : (b :: l).length + 1 - (1 + tv (b :: l)) =
        (b :: l).length - tv (b :: l) := by omega
    unfold wt
    rw [List.length_cons, List.length_cons (a := true), tv, tv]
    cases b <;> simp only [mismatch, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
      zero_add, h2, h1, pow_succ', Nat.add_mul, one_mul]
    omega

lemma mass (k n : ℕ) : (∑ l ∈ strings n, wt k l) ≤ 2*(k+1)^n := by
  induction n with
  | zero => simp [strings,wt,tv]
  | succ n ih =>
    cases n with
    | zero =>
      simp [strings,wt,tv]
      omega
    | succ n =>
      have hd : Disjoint ((strings (n+1)).map (prepend false))
          ((strings (n+1)).map (prepend true)) := by
        simp [disjoint_left]
      rw [strings, sum_union hd, sum_map, sum_map, ← sum_add_distrib, pow_succ, ← Nat.mul_assoc]
      have he : (∑ i ∈ strings (n+1), (wt k (prepend false i)+wt k (prepend true i))) =
          (∑ i ∈ strings (n+1), wt k i) * (k+1) := by
        rw [sum_mul]
        refine sum_congr rfl ?_
        intro l hl
        have hn : l ≠ [] := by
          intro h
          subst l
          simp [mem_strings] at hl
        exact (wt_cons k hn).trans (Nat.mul_comm _ _)
      rw [he]
      exact Nat.mul_le_mul_right _ ih

namespace Ordered
variable {V J : Type} [DecidableEq V] [DecidableEq J] [Fintype V] [Fintype J]
    (A : Ordered V J)

def slots := ∑ v, (A.ord v).length

def Far (b : J → Bool) (k : ℕ) : Prop :=
  ∀ x, A.Solves b x → k < A.score x

omit [Fintype V] in
lemma syndrome_unique {b b' : J → Bool} {x x' : J → V → Bool}
    (h : A.Solves b x) (h' : A.Solves b' x') (he : A.words x = A.words x') : b = b' := by
  funext j
  have hh : (b j).toNat = (b' j).toNat := by
    refine (h j).symm.trans (Eq.trans ?_ (h' j))
    congr 1
    refine sum_congr rfl ?_
    intro v hv
    have hm : j ∈ A.ord v := by
      rw [← List.mem_toFinset, A.complete]
      exact mem_filter.mpr ⟨mem_univ _,hv⟩
    exact congrArg Bool.toNat (List.map_inj_left.mp (congrFun he v) j hm)
  cases hb : b j <;> cases hb' : b' j <;> simp_all only [Bool.toNat_true,Bool.toNat_false,
    Nat.zero_ne_one,Nat.one_ne_zero]

theorem missing {r k : ℕ} (hk : k > 0) (hint :
    2^Fintype.card V * (k+1)^A.slots < 2^Fintype.card J * k^(A.slots-r)) :
    ∃ b, A.Far b r := by
  classical
  by_contra hn
  unfold Far at hn
  push Not at hn
  choose x hs hc using hn
  let code := fun b => A.words (x b)
  let scoreWt := fun w : V → List Bool => ∏ v, wt k (w v)
  let T := Fintype.piFinset (fun v => strings (A.ord v).length)
  have he : Function.Injective code := fun b b' h => A.syndrome_unique (hs b) (hs b') h
  have hsub : univ.image code ⊆ T := by
    intro w hw
    obtain ⟨b,_,rfl⟩ := mem_image.mp hw
    exact Fintype.mem_piFinset.mpr (fun v => by simp [code,words,mem_strings])
  have hu : (∑ w ∈ T, scoreWt w) ≤ 2^Fintype.card V * (k+1)^A.slots := by
    have hv := prod_le_prod (s := (univ : Finset V))
      (fun v _ => mass k (A.ord v).length)
    rw [prod_univ_sum,prod_mul_distrib,prod_const,card_univ,prod_pow_eq_pow_sum] at hv
    exact hv
  have hl : 2^Fintype.card J * k^(A.slots-r) ≤ ∑ w ∈ univ.image code, scoreWt w := by
    rw [sum_image he.injOn, ← Fintype.card_bool, ← Fintype.card_fun, ← card_univ,
      ← sum_const_nat (m := k^(A.slots-r)) (fun _ _ => rfl)]
    refine sum_le_sum ?_
    intro b _
    unfold scoreWt wt
    rw [prod_pow_eq_pow_sum, sum_tsub_distrib _ (fun v _ => tv_length (code b v))]
    refine Nat.pow_le_pow_right hk ?_
    have hb : (∑ v, tv (code b v)) ≤ r := hc b
    have ht : (∑ v, (code b v).length) = A.slots := by simp [code,words,slots]
    omega
  have hs' := sum_le_sum_of_subset_of_nonneg (f := scoreWt) hsub (fun _ _ _ => Nat.zero_le _)
  exact (not_le_of_gt hint) (hl.trans (hs'.trans hu))

end Ordered
end FixedHost
