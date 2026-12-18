module

public import Lemmata.PerfectComm.Colored.Budget
public import Lemmata.PerfectComm.Colored.Dual

/-! Multiple membership requests in the same coloring tree. A branch only needs
to shrink one of the colors assigned to a deficient vertex. -/
@[expose] public section
noncomputable section
namespace Lemmata.PerfectComm.Multi
open Finset Classical Weighted Iterated Colored
variable {α : Type} {G : SimpleGraph α} {w : α → ℝ} {V S X : Finset α}
  {b t r : ℕ} {p : ℝ} {d : α → ℕ} {C : Palette α b} {x : α}

def count (C : Palette α b) (x : α) := ∑ i, bit (x ∈ C i)

def feasible (G : SimpleGraph α) (d : α → ℕ) (X : Finset α)
    (C : Palette α b) (S : Finset α) :=
  ∃ A : Palette α b, (∀ i, G.IsIndepSet (A i : Set α)) ∧
    (∀ i, A i ⊆ C i) ∧ ∀ x ∈ S ∩ X, d x ≤ count A x

def shortage (d : α → ℕ) (X : Finset α) (C : Palette α b) :=
  X.filter fun x => count C x < d x

def trim (G : SimpleGraph α) (w : α → ℝ) (p : ℝ) (C : Palette α b) : Palette α b :=
  fun i => low G w p (C i)

theorem feasible_of_cliques [Fintype α] (pg : Perfect G)
    (cap : ∀ K : Finset α, K ⊆ S ∩ X → G.IsClique (K : Set α) → (∑ x ∈ K, d x) ≤ b) :
    feasible G d X (fun _ : Fin b => X) S := by
  let a (x : α) := if x ∈ S ∩ X then d x else 0
  have load : Load G a b := by
    intro K clique
    unfold a
    rw [← sum_filter]
    exact cap _ (fun _ h => (mem_filter.mp h).2)
      (fun _ hx _ hy ne => clique (mem_filter.mp hx).1 (mem_filter.mp hy).1 ne)
  obtain ⟨A,stable,eq⟩ := pg.weighted load
  refine ⟨fun i => A i.val ∩ X,?_,fun _ => inter_subset_right,?_⟩
  · intro i x hx y hy ne
    exact stable i.val (mem_range.mpr i.isLt) (mem_inter.mp hx).1 (mem_inter.mp hy).1 ne
  · intro x hx
    have dx : d x = ∑ i : Fin b, bit (x ∈ A i.val) := by
      rw [Fin.sum_univ_eq_sum_range (fun i => bit (x ∈ A i)),← eq]
      simp only [a,ite_eq_left hx]
    simpa [count,(mem_inter.mp hx).2] using dx.le

def choices (G : SimpleGraph α) (w : α → ℝ) (p : ℝ) (C : Palette α b) (x : α) :=
  univ.filter fun i => p < deg G w (C i) x

/-- An assigned color is available at every deficient sampled vertex. -/
lemma assigned_choice {A : Palette α b} (hx : x ∈ shortage d X (trim G w p C))
    (sub : ∀ i, A i ⊆ C i) (ful : d x ≤ count A x) :
    ∃ i, x ∈ A i ∧ p < deg G w (C i) x := by
  by_contra! no
  apply (mem_filter.mp hx).2.not_ge
  apply ful.trans
  apply sum_le_sum
  intro i _
  by_cases xa : x ∈ A i
  · have h : x ∈ trim G w p C i := mem_filter.mpr ⟨sub i xa,no i xa⟩
    simp [bit,h,xa]
  · simp [bit,xa]

lemma assigned_preserved {A : Palette α b} {i : Fin b}
    (stable : ∀ j, G.IsIndepSet (A j : Set α)) (sub : ∀ j, A j ⊆ C j)
    (xi : x ∈ A i) : ∀ j, A j ⊆ thin G C i x j := by
  intro j y yj
  unfold thin
  split
  · rename_i eq
    subst j
    refine mem_sdiff.mpr ⟨sub i yj,?_⟩
    intro adj
    have a := (mem_nbr.mp adj).2
    exact stable i xi yj a.ne a
  · exact sub j yj

lemma change (hx : x ∈ shortage d X (trim G w p C)) (xs : x ∈ S)
    (ok : feasible G d X C S) :
    ∃ i ∈ choices G w p C x, feasible G d X (thin G C i x) S := by
  obtain ⟨A,stable,sub,ful⟩ := ok
  obtain ⟨i,xi,high⟩ := assigned_choice hx sub (ful x (mem_inter.mpr ⟨xs,(mem_filter.mp hx).1⟩))
  exact ⟨i,mem_filter.mpr ⟨mem_univ _,high⟩,A,stable,assigned_preserved stable sub xi,ful⟩

lemma halve_many (nn : NN w) (pp : 0 < p) (hx : x ∈ shortage d X (trim G w p C))
    (budget : volume w C ≤ r*p)
    (ih : ∀ (B : Palette α b) (s : ℕ), (∀ i, B i ⊆ X) → volume w B ≤ s*p →
      draws w V (feasible G d X B) t (insert x S) ≤ (2:ℝ)^((b+1)*s) * (Weighted.mass w V-p/2)^t)
    (sub : ∀ i, C i ⊆ X) (cap : p ≤ Weighted.mass w V) :
    draws w V (feasible G d X C) t (insert x S) ≤
      ((2:ℝ)^((b+1)*r) * (Weighted.mass w V-p/2)^t) / 2 := by
  let I := choices G w p C x
  apply (draws_union nn I (fun i => feasible G d X (thin G C i x))
    (fun T h => change hx (h (mem_insert_self ..))) t).trans
  have pos : 0 ≤ Weighted.mass w V - p/2 := by linarith
  cases r with
  | zero =>
    have no : I = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have lt := (show p < deg G w (C i) x from (mem_filter.mp hi).2)
      simp only [Nat.cast_zero,zero_mul] at budget
      linarith only [pp,lt,budget,thin_volume w G C i x,volume_nn nn (thin G C i x)]
    rw [no,sum_empty]
    positivity
  | succ r =>
    have h (i) (hi : i ∈ I) : draws w V (feasible G d X (thin G C i x)) t (insert x S) ≤
        (2:ℝ)^((b+1)*r) * (Weighted.mass w V-p/2)^t := by
      apply ih _ _ (fun j => (thin_subset ..).trans (sub j))
      push_cast at budget
      linarith only [budget,(show p < deg G w (C i) x from (mem_filter.mp hi).2),thin_volume w G C i x]
    apply (sum_le_sum h).trans
    have card : (I.card:ℝ) ≤ 2^b := by
      have le : I.card ≤ b := (card_le_univ _).trans_eq (Fintype.card_fin _)
      exact_mod_cast (le.trans (Nat.lt_two_pow_self (n:=b)).le)
    rw [sum_const,nsmul_eq_mul,Nat.mul_succ,pow_add,pow_succ (2:ℝ) b]
    apply (mul_le_mul_of_nonneg_right card (by positivity)).trans_eq
    ring

end Lemmata.PerfectComm.Multi
