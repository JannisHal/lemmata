module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Permutation
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open Real (exp log)

namespace Packing

abbrev Draws (L n : ℕ) := Fin 3 → Equiv.Perm (Fin (L*n))

variable {L n k : ℕ}

def sample (ω : Draws L n) : Draw.Sample (L*n) n :=
  fun j i => (finProdFinEquiv.symm (ω i j) : Fin L × Fin n).2

def cells (L : ℕ) (B : Finset (Fin n)) : Finset (Fin (L*n)) :=
  univ.filter (fun y => (finProdFinEquiv.symm y : Fin L × Fin n).2 ∈ B)

lemma cell_count (L : ℕ) (B : Finset (Fin n)) : (cells L B).card = L * B.card := by
  have he : (cells L B).card = ((univ : Finset (Fin L)) ×ˢ B).card := by
    refine card_equiv finProdFinEquiv.symm ?_
    intro y
    simp [cells]
  rw [he,card_product,card_univ,Fintype.card_fin]

lemma regular (ω : Draws L n) (v : Fin (3*n)) :
    (univ.filter fun j => v ∈ Draw.row (sample ω) j).card = L := by
  obtain ⟨⟨i,u⟩,rfl⟩ := finProdFinEquiv.surjective v
  refine Eq.trans ?_ (show (cells L {u}).card = L by simp [cell_count])
  apply card_equiv (ω i)
  intro j
  simp [cells,Draw.in_row,sample]

lemma per_part (hL : 0 < L) (s : Finset (Fin (L*n))) (B : Finset (Fin n)) :
    (fits s (cells L B)).card * n^s.card ≤
      Fintype.card (Equiv.Perm (Fin (L*n))) * B.card ^ s.card := by
  have h := bound s (cells L B)
  rw [Fintype.card_fin,cell_count,mul_pow,mul_pow L B.card] at h
  apply Nat.le_of_mul_le_mul_left _ (Nat.pow_pos hL (n := s.card))
  rwa [mul_left_comm,mul_left_comm _ (Fintype.card _)]

def together (s : Finset (Fin (L*n))) (B : Fin 3 → Finset (Fin n)) : Finset (Draws L n) :=
  Fintype.piFinset fun i => fits s (cells L (B i))

lemma bound_three (hL : 0 < L) (s : Finset (Fin (L*n))) (hs : s.card = 2*k)
    (B : Fin 3 → Finset (Fin n)) (hB : B ∈ Draw.values n k) :
    (together s B).card * (n^3)^(2*k) ≤ Fintype.card (Draws L n) * (k^3)^(2*k) := by
  have hp := prod_le_prod (s := (univ : Finset (Fin 3))) (fun i _ => per_part hL s (B i))
  have he (i) : (B i).card = k := (mem_powersetCard.mp (Fintype.mem_piFinset.mp hB i)).2
  rw [together,Fintype.card_piFinset]
  simp only [prod_mul_distrib,he,hs,prod_const,card_univ,Fintype.card_fin] at hp
  rw [← pow_mul n,← pow_mul k,mul_comm 3 (2*k),pow_mul n,pow_mul k]
  simpa only [Draws,Fintype.card_fun,Fintype.card_fin] using hp

def bad (L n k : ℕ) : Finset (Draws L n) :=
  ((univ : Finset (Fin (L*n))).powersetCard (2*k)).biUnion fun s =>
    (Draw.values n k).biUnion fun B => together s B

lemma fits_mem {J : Type} [DecidableEq J] [Fintype J] (s t : Finset J) (π : Equiv.Perm J)
    (h : ∀ i ∈ s, π i ∈ t) : π ∈ fits s t := mem_filter.mpr ⟨mem_univ _,h⟩

lemma cover (ω : Draws L n) (h : sample ω ∈ Draw.bad (L*n) n k) : ω ∈ bad L n k := by
  obtain ⟨s,hs,h⟩ := mem_biUnion.mp h
  obtain ⟨B,hB,h⟩ := mem_biUnion.mp h
  refine mem_biUnion.mpr ⟨s,hs,mem_biUnion.mpr ⟨B,hB,Fintype.mem_piFinset.mpr ?_⟩⟩
  intro i
  refine fits_mem _ _ _ ?_
  intro j hj
  have hh := Fintype.mem_piFinset.mp h j
  rw [ite_eq_left hj] at hh
  exact mem_filter.mpr ⟨mem_univ _,Fintype.mem_piFinset.mp hh i⟩

lemma union_bound {A B : Type} [DecidableEq B] (s : Finset A) (f : A → Finset B)
    (c M : ℕ) (h : ∀ i ∈ s, (f i).card * c ≤ M) :
    (s.biUnion f).card * c ≤ s.card * M := by
  refine (Nat.mul_le_mul_right c card_biUnion_le).trans ?_
  rw [sum_mul]
  simpa using sum_le_sum h

lemma size_bound (hL : 0 < L) (n k : ℕ) :
    (bad L n k).card * (n^3)^(2*k) ≤ (L*n).choose (2*k) * ((n.choose k)^3 *
      (Fintype.card (Draws L n) * (k^3)^(2*k))) := by
  have he : (Draw.values n k).card = (n.choose k)^3 := by
    simp [Draw.values,Fintype.card_piFinset,card_powersetCard]
  have hs : ((univ : Finset (Fin (L*n))).powersetCard (2*k)).card =
      (L*n).choose (2*k) := by simp [card_powersetCard]
  rw [← he,← hs]
  apply union_bound
  intro s h
  exact union_bound _ _ _ _ (bound_three hL s (mem_powersetCard.mp h).2)

end Packing

namespace Packing

lemma first_count (m k : ℕ) :
    m.choose (2*k) * k^(2*k) ≤ (2*m)^(2*k) := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^(2*k))
  calc
    _ = m.choose (2*k) * (2*k)^(2*k) := by rw [mul_pow]; ring
    _ ≤ (4*m)^(2*k) := Draw.choose_bound _ _
    _ = _ := by rw [← mul_pow]; ring

lemma census (L n k : ℕ) (hk : 1024*L^2*k ≤ n) :
    4^k * ((L*n).choose (2*k) * ((n.choose k)^3 * (k^3)^(2*k))) ≤ (n^3)^(2*k) := by
  have h : (2*(L*n))^2 * (4*n)^3 * (4*k) ≤ (n^3)^2 := by
    calc
      _ = 1024*L^2*k*n^5 := by ring
      _ ≤ n*n^5 := Nat.mul_le_mul_right _ hk
      _ = _ := by ring
  calc
    _ = ((L*n).choose (2*k) * k^(2*k)) * (n.choose k * k^k)^3 * (4*k)^k := by
      rw [mul_pow (4:ℕ),mul_pow (n.choose k)]
      ring
    _ ≤ (2*(L*n))^(2*k) * ((4*n)^k)^3 * (4*k)^k :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (first_count (L*n) k)
        (Nat.pow_le_pow_left (Draw.choose_bound n k) 3))
    _ = ((2*(L*n))^2 * (4*n)^3 * (4*k))^k := by
      rw [mul_pow _ (4*k),mul_pow _ ((4*n)^3),← pow_mul (2*(L*n)),
        ← pow_mul (4*n) k,← pow_mul (4*n) 3,mul_comm k 3]
    _ ≤ ((n^3)^2)^k := Nat.pow_le_pow_left h _
    _ = _ := (pow_mul _ _ _).symm

lemma rare {L n k : ℕ} (hL : 0 < L) (hn : 0 < n) (hk : 1024*L^2*k ≤ n) :
    4^k * (bad L n k).card ≤ Fintype.card (Draws L n) := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (n^3)^(2*k))
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ (size_bound hL n k)).trans ?_
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left _ (census L n k hk))
  ring

end Packing

/-- A fixed-size regular instance, with one contact per part in every
row and a linear binary independence radius. -/
theorem regular_supply {L n d : ℕ} (hL : 0 < L) (hn : 0 < n) (hd : 1024*L^2*d ≤ n) :
    ∃ S : Fin (L*n) → Finset (Fin (3*n)), (∀ j, (S j).card = 3) ∧
      (∀ v, (univ.filter fun j => v ∈ S j).card = L) ∧
      (∃ ω, S = Draw.row ω) ∧ IndependentTo S (2*d) := by
  open Packing in
    have hh : ((range d).biUnion fun i => bad L n (i+1)).card <
        (univ : Finset (Draws L n)).card := by
      rw [card_univ]
      refine lt_of_le_of_lt card_biUnion_le ?_
      apply Draw.geom Fintype.card_pos (fun k => (bad L n k).card)
      intro k hk
      exact rare hL hn ((Nat.mul_le_mul_left _ hk).trans hd)
    obtain ⟨ω,_,hω⟩ := exists_mem_notMem_of_card_lt_card hh
    refine ⟨Draw.row (sample ω),Draw.triple _,regular ω,⟨_,rfl⟩,?_⟩
    by_contra hf
    have hd' : d ≤ n := (Nat.le_mul_of_pos_left d (by positivity : 0 < 1024*L^2)).trans hd
    obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp (Draw.capture hd' (sample ω) hf)
    exact hω (mem_biUnion.mpr ⟨i,hi,cover ω hi'⟩)

end FixedHost.Rank
