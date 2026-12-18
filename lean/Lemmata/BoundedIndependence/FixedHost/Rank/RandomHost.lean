module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Host
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-!
Choose three coordinates independently per row, one from each part.
A binary dependency on 2k rows uses at most k coordinates in each part.
A direct count, with three independent choices of enclosing k-sets, suffices.
No logarithms or asymptotic estimates are needed for the finite inequality.
-/
namespace FixedHost.Rank
namespace Draw
open Finset

lemma choose_bound (n k : ℕ) : n.choose k * k^k ≤ (4*n)^k := by
  have ha (r : ℕ) : k ^ r ≤ (k+1).ascFactorial r := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ',Nat.ascFactorial_succ]
      exact Nat.mul_le_mul (by omega) ih
  have hb : k^k ≤ k.factorial * 4^k := by
    have hh := ha k
    rw [Nat.ascFactorial_eq_factorial_mul_choose] at hh
    refine hh.trans (Nat.mul_le_mul_left _ ?_)
    apply (Nat.choose_le_two_pow _ _).trans
    rw [← two_mul,pow_mul]
    exact le_rfl
  calc
    _ ≤ n.choose k * (k.factorial * 4^k) := Nat.mul_le_mul_left _ hb
    _ = 4^k * n.descFactorial k := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
    _ ≤ _ := by rw [mul_pow]; exact Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow n k)

lemma large_choose (n k : ℕ) :
    (3000*n).choose (2*k) * k^(2*k) ≤ (6000*n)^(2*k) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(2*k))
  calc
    _ = (3000*n).choose (2*k) * (2*k)^(2*k) := by rw [mul_pow]; ring
    _ ≤ (4*(3000*n))^(2*k) := choose_bound _ _
    _ = _ := by rw [← mul_pow]; ring

def count (m n k : ℕ) : ℕ :=
  m.choose (2*k) * ((n.choose k)^3 * ((k^3)^(2*k) * (n^3)^(m-2*k)))

lemma term (n k : ℕ) (hk : 10000000000*k ≤ n) :
    4^k * count (3000*n) n k ≤ (n^3)^(3000*n) := by
  have h : (6000*n)^2 * (4*n)^3 * (4*k) ≤ (n^3)^2 := by
    calc
      _ = 9216000000*k*n^5 := by ring
      _ ≤ n*n^5 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  calc
    _ = ((3000*n).choose (2*k) * k^(2*k)) * (n.choose k * k^k)^3 *
        (4*k)^k * (n^3)^(3000*n-2*k) := by
          unfold count
          rw [mul_pow (4:ℕ),mul_pow (n.choose k)]
          ring
    _ ≤ (6000*n)^(2*k) * ((4*n)^k)^3 * (4*k)^k * (n^3)^(3000*n-2*k) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (Nat.mul_le_mul (large_choose n k) (Nat.pow_le_pow_left (choose_bound n k) 3)))
    _ = ((6000*n)^2 * (4*n)^3 * (4*k))^k * (n^3)^(3000*n-2*k) := by
      rw [mul_pow _ (4*k),mul_pow _ ((4*n)^3),← pow_mul (6000*n),
        ← pow_mul (4*n) k,← pow_mul (4*n) 3,mul_comm k 3]
    _ ≤ ((n^3)^2)^k * (n^3)^(3000*n-2*k) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h _)
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.add_sub_of_le (by omega : 2*k ≤ 3000*n)]

lemma geom {N : ℕ} (hN : 0 < N) (f : ℕ → ℕ) (d : ℕ)
    (h : ∀ k ≤ d, 4^k * f k ≤ N) : (∑ i ∈ range d, f (i+1)) < N := by
  have aux (r : ℕ) (hr : r ≤ d) :
      2 * 4^r * (∑ i ∈ range r, f (i+1)) + N ≤ 4^r * N := by
    induction r with
    | zero => simp
    | succ r ih =>
      have hf := h (r+1) hr
      have hh := ih (by omega)
      rw [pow_succ] at hf
      rw [sum_range_succ,pow_succ]
      linarith
  have a := aux d le_rfl
  apply Nat.lt_of_mul_lt_mul_left (a := 4^d)
  linarith [Nat.zero_le (4^d * ∑ i ∈ range d, f (i+1))]

variable {m n : ℕ}

abbrev Sample (m n : ℕ) := Fin m → Fin 3 → Fin n

def row (ω : Sample m n) (j : Fin m) : Finset (Fin (3*n)) :=
  univ.image fun i => finProdFinEquiv (i,ω j i)

lemma triple (ω : Sample m n) (j : Fin m) : (row ω j).card = 3 := by
  have hi : Function.Injective (fun i => finProdFinEquiv (i,ω j i)) := by
    intro i i' he
    exact congrArg Prod.fst (finProdFinEquiv.injective he)
  rw [row,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

lemma in_row (ω : Sample m n) (j : Fin m) (i : Fin 3) (v : Fin n) :
    finProdFinEquiv (i,v) ∈ row ω j ↔ ω j i = v := by
  simp [row]

def values (n k : ℕ) := Fintype.piFinset
  (fun _ : Fin 3 => (univ : Finset (Fin n)).powersetCard k)

def restrictTo (s : Finset (Fin m)) (B : Fin 3 → Finset (Fin n)) :
    Finset (Sample m n) :=
  Fintype.piFinset (fun j => if j ∈ s then Fintype.piFinset B else univ)

def bad (m n k : ℕ) : Finset (Sample m n) :=
  ((univ : Finset (Fin m)).powersetCard (2*k)).biUnion fun s =>
    (values n k).biUnion fun B => restrictTo s B

lemma restrict_card {k : ℕ} (s : Finset (Fin m)) (hs : s.card = 2*k)
    (B : Fin 3 → Finset (Fin n)) (hB : B ∈ values n k) :
    (restrictTo s B).card = (k^3)^(2*k) * (n^3)^(m-2*k) := by
  have hc : ∀ i, (B i).card = k :=
    fun i => (mem_powersetCard.mp (Fintype.mem_piFinset.mp hB i)).2
  have hb : (Fintype.piFinset B).card = k^3 := by
    simp [Fintype.card_piFinset,hc]
  have hu : (univ : Finset (Fin 3 → Fin n)).card = n^3 := by simp
  unfold restrictTo
  rw [Fintype.card_piFinset]
  simp only [apply_ite Finset.card,hb,hu]
  rw [prod_ite,prod_const,prod_const,filter_mem_eq_inter,univ_inter]
  have he := card_filter_add_card_filter_not (s := univ) (fun j => j ∈ s)
  rw [filter_mem_eq_inter,univ_inter,card_univ,Fintype.card_fin] at he
  rw [show (univ.filter fun j => j ∉ s).card = m-2*k by omega,hs]

lemma bad_card (m n k : ℕ) : (bad m n k).card ≤ count m n k := by
  have hB : (values n k).card = (n.choose k)^3 := by
    simp [values,Fintype.card_piFinset,card_powersetCard]
  unfold count
  rw [← hB,show m.choose (2*k) =
      ((univ : Finset (Fin m)).powersetCard (2*k)).card by simp [card_powersetCard]]
  refine card_biUnion_le_card_mul _ _ _ ?_
  intro s hs
  refine card_biUnion_le_card_mul _ _ _ ?_
  intro B h
  exact le_of_eq (restrict_card s (mem_powersetCard.mp hs).2 B h)

lemma enclose {J : Type} (s : Finset J) (g : J → Fin n)
    (h : ∀ v, Even (s.filter fun j => g j = v).card)
    {k : ℕ} (hs : s.card = 2*k) (hk : k ≤ n) :
    ∃ B : Finset (Fin n), B.card = k ∧ ∀ j ∈ s, g j ∈ B := by
  have hc : 2 * (s.image g).card ≤ s.card := by
    calc
      _ = ∑ _v ∈ s.image g, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ s.image g, (s.filter fun j => g j = v).card := by
        refine sum_le_sum ?_
        intro v hv
        obtain ⟨j,hj,hjv⟩ := mem_image.mp hv
        have hpos : 0 < (s.filter fun j => g j = v).card :=
          card_pos.mpr ⟨j,mem_filter.mpr ⟨hj,hjv⟩⟩
        obtain ⟨a,ha⟩ := h v
        omega
      _ ≤ _ := by rw [sum_card_fiberwise_eq_card_filter]; apply card_filter_le
  obtain ⟨B,hB,_,hB'⟩ := exists_subsuperset_card_eq (subset_univ (s.image g))
    (show (s.image g).card ≤ k by omega) (by simpa using hk)
  exact ⟨B,hB',fun j hj => hB (mem_image_of_mem _ hj)⟩

lemma capture {d : ℕ} (hd : d ≤ n) (ω : Sample m n) (hf : ¬IndependentTo (row ω) (2*d)) :
    ω ∈ (range d).biUnion fun i => bad m n (i+1) := by
  unfold IndependentTo at hf
  push Not at hf
  obtain ⟨s,hne,hsize,hf⟩ := hf
  have he (i : Fin 3) (v : Fin n) : Even (s.filter fun j => ω j i = v).card := by
    have hh := Nat.not_odd_iff_even.mp (hf (finProdFinEquiv (i,v)))
    simpa only [in_row] using hh
  have hs : Even s.card := by
    have h := Finset.even_sum (s := univ) _ (fun v _ => he 0 v)
    rwa [sum_card_fiberwise_eq_card_filter s univ (fun j => ω j 0),
      filter_eq_self.mpr (by simp)] at h
  obtain ⟨k,hk⟩ := hs
  have hp := card_pos.mpr hne
  cases k with
  | zero => omega
  | succ i =>
    have hk' : s.card = 2*(i+1) := by omega
    choose B hB hm using fun l => enclose s (fun j => ω j l) (he l) hk' (by omega)
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),?_⟩
    refine mem_biUnion.mpr ⟨s,mem_powersetCard.mpr ⟨subset_univ _,hk'⟩,?_⟩
    refine mem_biUnion.mpr ⟨B,Fintype.mem_piFinset.mpr (fun l =>
      mem_powersetCard.mpr ⟨subset_univ _,hB l⟩),?_⟩
    refine Fintype.mem_piFinset.mpr ?_
    intro j
    by_cases hj : j ∈ s
    · rw [ite_eq_left hj]
      exact Fintype.mem_piFinset.mpr (fun l => hm l j hj)
    · rw [ite_eq_right hj]
      exact mem_univ _

end Draw

/-- Tripartite row systems of density 1000 with a linear independence radius.
    This count is independent of the later choice of the right-hand side. -/
theorem supply {n d : ℕ} (hn : 0 < n) (hd : 10000000000*d ≤ n) :
    ∃ S : Fin (3000*n) → Finset (Fin (3*n)), (∀ j, (S j).card = 3) ∧
      IndependentTo S (2*d) := by
  open Draw Finset in
    have h : ((range d).biUnion fun i => bad (3000*n) n (i+1)).card <
        (univ : Finset (Sample (3000*n) n)).card := by
      simp only [card_univ,Sample,Fintype.card_fun,Fintype.card_fin]
      refine lt_of_le_of_lt card_biUnion_le ?_
      apply geom (by positivity) (fun k => (bad (3000*n) n k).card)
      intro k hk
      exact (Nat.mul_le_mul_left _ (bad_card _ _ _)).trans (term n k (by omega))
    obtain ⟨ω,_,hω⟩ := exists_mem_notMem_of_card_lt_card h
    refine ⟨row ω,triple ω,?_⟩
    by_contra hf
    exact hω (capture (by omega) ω hf)

end FixedHost.Rank
