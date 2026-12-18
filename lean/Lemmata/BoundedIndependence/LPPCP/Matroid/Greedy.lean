module

public import Lemmata.BoundedIndependence.LPPCP.Matroid.Box
public import Mathlib.Combinatorics.Matroid.Minor.Restrict

/-! Greedy optimization from an actual independence oracle. After sorting, the
algorithm makes exactly one oracle call per ground element. We count those
calls, not bit operations inside the field or the comparison routine. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
open scoped Classical
namespace LPPCP.Bases.Greedy
variable {E : Type} [DecidableEq E] {M : Matroid E}

def Oracle (M : Matroid E) (ok : Finset E → Bool) : Prop :=
  ∀ I, ok I = true ↔ M.Indep (I : Set E)

def scan (ok : Finset E → Bool) : List E → Finset E → Finset E × ℕ
  | [], I => (I,0)
  | e :: l, I =>
    let next := if ok (insert e I) then insert e I else I
    let answer := scan ok l next
    (answer.1,answer.2+1)

def value (w : E → ℝ) (I : Finset E) := ∑ e ∈ I, w e

def gain (w : E → ℝ) (t : ℝ) (I : Finset E) := ∑ e ∈ I, (w e - t)

structure Prefix (M : Matroid E) (w : E → ℝ) (U I : Finset E) : Prop where
  indep : M.Indep (I : Set E)
  maximal : ∀ e ∈ U, M.Indep (insert e (I : Set E)) → e ∈ I
  best : ∀ t, (∀ e ∈ U, t ≤ w e) → ∀ J : Independent M, gain w t (J.val ∩ U) ≤ gain w t I

variable {ok : Finset E → Bool} {w : E → ℝ} {U I : Finset E}

lemma Prefix.size (p : Prefix M w U I) (J : Independent M) : (J.val ∩ U).card ≤ I.card := by
  by_contra! h
  have hj : M.Indep ((J.val ∩ U : Finset E) : Set E) :=
    J.property.subset (fun _ hx => (mem_inter.mp hx).1)
  obtain ⟨e,he,hn,hi⟩ := p.indep.augment_finset hj h
  exact hn (p.maximal e (mem_inter.mp he).2 hi)

lemma gain_insert (a : E) (U : Finset E) : gain w (w a) (insert a U) = gain w (w a) U := by
  by_cases ha : a ∈ U
  · rw [insert_eq_of_mem ha]
  · simp [gain,sum_insert ha]

lemma Prefix.step (p : Prefix M w U I) (ho : Oracle M ok) (a : E) (ha : ∀ e ∈ U, w a ≤ w e) :
    Prefix M w (insert a U) (if ok (insert a I) then insert a I else I) := by
  let T := if ok (insert a I) then insert a I else I
  have hi : M.Indep (T : Set E) := by
    unfold T; split
    · next h => exact (ho _).mp h
    · exact p.indep
  have hs : I ⊆ T := by unfold T; split <;> simp
  have hm (e : E) (he : e ∈ insert a U) (h : M.Indep (insert e (T : Set E))) : e ∈ T := by
    have H := h.subset (Set.insert_subset_insert (show (I : Set E) ⊆ T from hs))
    rcases mem_insert.mp he with rfl|he
    · have h' : ok (insert e I) = true := (ho _).mpr (by rw [coe_insert]; exact H)
      simp [T,h']
    · exact hs (p.maximal e he H)
  refine ⟨hi,hm,?_⟩
  intro t ht J
  have hcard : (J.val ∩ insert a U).card ≤ T.card := by
    by_contra! h
    have hj : M.Indep ((J.val ∩ insert a U : Finset E) : Set E) :=
      J.property.subset (fun _ hx => (mem_inter.mp hx).1)
    obtain ⟨e,he,hn,hie⟩ := hi.augment_finset hj h
    exact hn (hm e (mem_inter.mp he).2 hie)
  have he : gain w (w a) (J.val ∩ insert a U) = gain w (w a) (J.val ∩ U) := by
    by_cases h : a ∈ J.val
    · rw [inter_insert_of_mem h,gain_insert]
    · rw [inter_insert_of_notMem h]
  have hb : gain w (w a) (J.val ∩ insert a U) ≤ gain w (w a) T := by
    rw [he]; unfold T; split
    · rw [gain_insert]; exact p.best _ ha J
    · exact p.best _ ha J
  have hc : ((J.val ∩ insert a U).card:ℝ) ≤ T.card := by exact_mod_cast hcard
  change _ ≤ gain w t T
  simp only [gain,sum_sub_distrib,sum_const,nsmul_eq_mul] at hb ⊢
  linarith only [hb,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (ht a (mem_insert_self ..)))]

lemma scanned (ho : Oracle M ok) (l : List E) (p : Prefix M w U I)
    (hl : l.Pairwise (fun i j => w j ≤ w i)) (hh : ∀ a ∈ l, ∀ e ∈ U, w a ≤ w e) :
    Prefix M w (l.toFinset ∪ U) (scan ok l I).1 ∧ (scan ok l I).2 = l.length := by
  induction l generalizing I U with
  | nil => simpa [scan] using p
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.pairwise_cons.mp hl
    have h := ih (p.step ho a (hh a (by simp))) hl (by
      intro b hb e he; rcases mem_insert.mp he with rfl|he
      · exact ha _ hb
      · exact hh _ (by simp [hb]) _ he)
    have he : (a :: l).toFinset ∪ U = l.toFinset ∪ insert a U := by ext; simp
    rw [he,scan]; exact ⟨h.1,congrArg (· + 1) h.2⟩

variable [Fintype E]

def run (ok : Finset E → Bool) (w : E → ℝ) :=
  scan ok (univ.toList.mergeSort (fun i j => decide (w j ≤ w i))) ∅

lemma invariant (ho : Oracle M ok) (w : E → ℝ) :
    Prefix M w univ (run ok w).1 ∧ (run ok w).2 = Fintype.card E := by
  let le := fun i j => decide (w j ≤ w i)
  let l := univ.toList.mergeSort le
  have hl : l.Pairwise (fun i j => w j ≤ w i) := by
    have ht : ∀ i j k, le i j → le j k → le i k := by
      simp only [le,decide_eq_true_eq]; exact fun _ _ _ a b => b.trans a
    have hd : ∀ i j, (le i j || le j i) = true := by simp [le,le_total]
    simpa [le,l] using List.pairwise_mergeSort ht hd (univ : Finset E).toList
  have p : Prefix M w ∅ ∅ := ⟨by simp,by simp,by simp [gain]⟩
  have he : l.toFinset = univ := by ext; simp [l]
  have hc : l.length = Fintype.card E := by simp [l]
  have h := scanned ho l p hl (by simp)
  rw [he,union_empty,hc] at h; exact h

/-- Exact maximum-weight basis, including signed weights, with explicit call count. -/
theorem maximum (ho : Oracle M ok) (w : E → ℝ) :
    (run ok w).2 = Fintype.card E ∧ M.IsBase ((run ok w).1 : Set E) ∧
      ∀ B : Base M, value w B.val ≤ value w (run ok w).1 := by
  obtain ⟨p,hc⟩ := invariant ho w
  have hb := p.indep.isBase_of_forall_insert (fun e he h => he.2 (p.maximal e (mem_univ _) h))
  refine ⟨hc,hb,?_⟩
  intro B
  have he : B.val.card = (run ok w).1.card := by simpa using B.property.ncard_eq_ncard_of_isBase hb
  have ht (e : E) (_ : e ∈ univ) : -(∑ i, |w i|) ≤ w e := by
    have h := single_le_sum (f := fun i => |w i|) (fun _ _ => abs_nonneg _) (mem_univ e)
    linarith [neg_le_abs (w e)]
  have h := p.best _ ht ⟨B.val,B.property.indep⟩
  simp only [gain,inter_univ,sum_sub_distrib,sum_const,nsmul_eq_mul,he,sub_le_sub_iff_right] at h
  exact h

theorem minimum (ho : Oracle M ok) (w : E → ℝ) :
    (run ok (-w)).2 = Fintype.card E ∧ M.IsBase ((run ok (-w)).1 : Set E) ∧
      ∀ B : Base M, value w (run ok (-w)).1 ≤ value w B.val := by
  obtain ⟨hc,hb,h⟩ := maximum ho (-w)
  exact ⟨hc,hb,fun B => by simpa [value] using h B⟩

/-- For arbitrary signed weights keep the nonnegative elements of a basis
optimized with the negative coefficients clipped to zero. -/
def select (ok : Finset E → Bool) (w : E → ℝ) :=
  let b := run ok (fun e => max (w e) 0)
  (b.1.filter (fun e => 0 ≤ w e),b.2)

theorem independent (ho : Oracle M ok) (w : E → ℝ) :
    (select ok w).2 = Fintype.card E ∧ M.Indep ((select ok w).1 : Set E) ∧
      ∀ J : Independent M, value w J.val ≤ value w (select ok w).1 := by
  let u := fun e => max (w e) 0
  obtain ⟨p,hc⟩ := invariant ho u
  refine ⟨hc,p.indep.subset (fun _ h => (mem_filter.mp h).1),?_⟩
  intro J
  have h := p.best 0 (fun _ _ => le_max_right _ _) J
  have ht : value u (run ok u).1 = value w (select ok w).1 := by
    change (∑ e ∈ (run ok u).1, u e) = ∑ e ∈ (run ok u).1 with 0 ≤ w e, w e
    rw [sum_filter]; apply sum_congr rfl; intro e _; unfold u
    split
    · next h => exact max_eq_left h
    · next h => exact max_eq_right (not_le.mp h).le
  rw [← ht]
  exact (sum_le_sum (s := J.val) (fun e _ => le_max_left (w e) 0)).trans (by simpa [gain,value,u] using h)

end LPPCP.Bases.Greedy

namespace LPPCP.Bases.RS

def check (n d : ℕ) (I : Finset (Ground (M n))) :=
  decide (I.card ≤ M n ∧ ∀ b : Bool, (I ∩ price n (oracle (nodes n) (alphabet n) (guess I b))).card ≤ M n - d)

theorem check_oracle (n d : ℕ) (hd : d ≤ D n) : Greedy.Oracle (instanceAt n d hd).M (check n d) := by
  intro I; rw [check,decide_eq_true_eq]; exact (test n d hd I).symm

namespace Large

def check (n : ℕ) (I : Finset (Point (GF n) (rank n))) :=
  decide (I.card ≤ rank n ∧ (I ∩ center (locations n) (candidate (locations n) (dim n) (K n) I)).card ≤ rank n - K n)

theorem check_oracle (n : ℕ) : Greedy.Oracle (family n) (check n) := by
  intro I; rw [check,decide_eq_true_eq]; exact (test n I).symm

end Large
end LPPCP.Bases.RS
