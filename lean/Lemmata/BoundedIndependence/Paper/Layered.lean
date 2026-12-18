module

public import Lemmata.BoundedIndependence.FixedHost.Rank.Regular
public import Mathlib

/-!
# Lemma 5.2 of the main paper with prescribed layers

The regular triples of `FixedHost.Rank.regular_supply` come from one permutation of the `L n`
slots of each part. Here, as in the paper's proof, every layer and every part gets its own
permutation of the `n` variables, so every variable occurs exactly once in each of the `L` layers
of `n` rows. A dependence of size `2j` meets each layer in some rows, whose variables in one part
all lie in a prescribed set of `j` variables with probability at most `(j/n)` per row, by sampling
without replacement; the union bound is the same as for one permutation per part.
-/

@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence
open Finset FixedHost FixedHost.Rank
open Real (exp log)

namespace Paper.Layered

/-- One permutation of the `n` variables per part and per layer. -/
abbrev Draws (L n : ℕ) := Fin 3 → Fin L → Equiv.Perm (Fin n)

variable {L n k : ℕ}

/-- Row `(ℓ, r)` reads, in part `i`, the variable `ω i ℓ r`. -/
def sample (ω : Draws L n) : Draw.Sample (L*n) n :=
  fun j i => ω i (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2

/-- The positions within layer `ℓ` of the rows of `s`. -/
def slice (s : Finset (Fin (L*n))) (ℓ : Fin L) : Finset (Fin n) :=
  (s.filter fun j => (finProdFinEquiv.symm j).1 = ℓ).image fun j => (finProdFinEquiv.symm j).2

lemma slice_card (s : Finset (Fin (L*n))) (ℓ : Fin L) :
    (slice s ℓ).card = (s.filter fun j => (finProdFinEquiv.symm j).1 = ℓ).card := by
  refine card_image_of_injOn fun j hj j' hj' he => ?_
  have h1 := (mem_filter.mp hj).2
  have h2 := (mem_filter.mp hj').2
  apply finProdFinEquiv.symm.injective
  exact Prod.ext (h1.trans h2.symm) he

lemma sum_slice (s : Finset (Fin (L*n))) : ∑ ℓ, (slice s ℓ).card = s.card := by
  simp only [slice_card]
  exact (card_eq_sum_card_fiberwise (fun j _ => mem_univ (finProdFinEquiv.symm j).1)).symm

/-- The draws carrying, in every part, the rows of `s` into the prescribed sets. -/
def together (s : Finset (Fin (L*n))) (B : Fin 3 → Finset (Fin n)) : Finset (Draws L n) :=
  Fintype.piFinset fun i => Fintype.piFinset fun ℓ => Packing.fits (slice s ℓ) (B i)

lemma per_part (s : Finset (Fin (L*n))) (B : Finset (Fin n)) :
    (Fintype.piFinset fun ℓ => Packing.fits (slice s ℓ) B).card * n^s.card ≤
      (Fintype.card (Equiv.Perm (Fin n)))^L * B.card ^ s.card := by
  rw [Fintype.card_piFinset, ← sum_slice s, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum,
    ← prod_mul_distrib]
  have h : ∏ _ℓ : Fin L, Fintype.card (Equiv.Perm (Fin n)) =
      (Fintype.card (Equiv.Perm (Fin n)))^L := by simp
  rw [← h, ← prod_mul_distrib]
  refine prod_le_prod' fun ℓ _ => ?_
  have hb := Packing.bound (slice s ℓ) B
  rwa [Fintype.card_fin] at hb

lemma bound_three (s : Finset (Fin (L*n))) (hs : s.card = 2*k)
    (B : Fin 3 → Finset (Fin n)) (hB : B ∈ Draw.values n k) :
    (together s B).card * (n^3)^(2*k) ≤ Fintype.card (Draws L n) * (k^3)^(2*k) := by
  have hp := prod_le_prod' (s := (univ : Finset (Fin 3))) (fun i _ => per_part s (B i))
  have he (i) : (B i).card = k := (mem_powersetCard.mp (Fintype.mem_piFinset.mp hB i)).2
  rw [together, Fintype.card_piFinset]
  simp only [prod_mul_distrib, he, hs, prod_const, card_univ, Fintype.card_fin] at hp
  have hc : Fintype.card (Draws L n) = ((Fintype.card (Equiv.Perm (Fin n)))^L)^3 := by
    simp [Draws, Fintype.card_fun, Fintype.card_fin]
  rw [hc, ← pow_mul n, ← pow_mul k, mul_comm 3 (2*k), pow_mul n, pow_mul k]
  exact hp

/-- The draws with a dependence of size `2k`. -/
def bad (L n k : ℕ) : Finset (Draws L n) :=
  ((univ : Finset (Fin (L*n))).powersetCard (2*k)).biUnion fun s =>
    (Draw.values n k).biUnion fun B => together s B

lemma cover (ω : Draws L n) (h : sample ω ∈ Draw.bad (L*n) n k) : ω ∈ bad L n k := by
  obtain ⟨s, hs, h⟩ := mem_biUnion.mp h
  obtain ⟨B, hB, h⟩ := mem_biUnion.mp h
  refine mem_biUnion.mpr ⟨s, hs, mem_biUnion.mpr ⟨B, hB, Fintype.mem_piFinset.mpr fun i =>
    Fintype.mem_piFinset.mpr fun ℓ => Packing.fits_mem _ _ _ ?_⟩⟩
  intro r hr
  obtain ⟨j, hj, hjr⟩ := mem_image.mp hr
  obtain ⟨hjs, hjl⟩ := mem_filter.mp hj
  have hh := Fintype.mem_piFinset.mp h j
  rw [ite_eq_left hjs] at hh
  have := Fintype.mem_piFinset.mp hh i
  simp only [sample] at this
  rwa [hjl, hjr] at this

lemma size_bound (n k : ℕ) :
    (bad L n k).card * (n^3)^(2*k) ≤ (L*n).choose (2*k) * ((n.choose k)^3 *
      (Fintype.card (Draws L n) * (k^3)^(2*k))) := by
  have he : (Draw.values n k).card = (n.choose k)^3 := by
    simp [Draw.values, Fintype.card_piFinset, card_powersetCard]
  have hs : ((univ : Finset (Fin (L*n))).powersetCard (2*k)).card =
      (L*n).choose (2*k) := by simp [card_powersetCard]
  rw [← he, ← hs]
  apply Packing.union_bound
  intro s h
  exact Packing.union_bound _ _ _ _ (bound_three s (mem_powersetCard.mp h).2)

lemma rare (hn : 0 < n) (hk : 1024*L^2*k ≤ n) :
    4^k * (bad L n k).card ≤ Fintype.card (Draws L n) := by
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (n^3)^(2*k))
  rw [mul_assoc]
  refine (Nat.mul_le_mul_left _ (size_bound n k)).trans ?_
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_left _ (Packing.census L n k hk))
  ring

/-- Every variable occurs exactly once in every layer. -/
lemma once (ω : Draws L n) (ℓ : Fin L) (v : Fin (3*n)) :
    (univ.filter fun j => (finProdFinEquiv.symm j).1 = ℓ ∧ v ∈ Draw.row (sample ω) j).card = 1 := by
  obtain ⟨⟨i, u⟩, rfl⟩ := finProdFinEquiv.surjective v
  rw [card_eq_one]
  refine ⟨finProdFinEquiv (ℓ, (ω i ℓ).symm u), ?_⟩
  ext j
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Draw.in_row, sample]
  constructor
  · rintro ⟨hl, hu⟩
    apply finProdFinEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    refine Prod.ext hl ?_
    rw [← hu, hl]; simp
  · rintro rfl
    simp

/-- Every variable occurs in exactly `L` rows. -/
lemma regular (ω : Draws L n) (v : Fin (3*n)) :
    (univ.filter fun j => v ∈ Draw.row (sample ω) j).card = L := by
  rw [card_eq_sum_card_fiberwise (f := fun j => (finProdFinEquiv.symm j).1)
    (t := univ) (fun j _ => mem_univ _)]
  have h (ℓ : Fin L) : ((univ.filter fun j => v ∈ Draw.row (sample ω) j).filter
      fun j => (finProdFinEquiv.symm j).1 = ℓ).card = 1 := by
    rw [filter_filter]
    have := once ω ℓ v
    rw [← this]
    congr 1
    ext j; simp [and_comm]
  rw [Finset.sum_congr rfl (fun ℓ _ => h ℓ)]
  simp

/-- **Lemma 5.2 of the main paper, layered.** Let `L, n ≥ 1` and `d ≥ 0` with `1024 L² d ≤ n`.
There is an `L n × 3 n` binary matrix (rows `S j` of three variables) that is independent through
`2d`, has three parts of `n` variables with one variable from each part in every row, has each
variable in exactly `L` rows, and in which, for the `L` layers of `n` rows (row `j` lies in layer
`(finProdFinEquiv.symm j).1`), every variable occurs exactly once in each layer. -/
theorem layered_supply {d : ℕ} (hL : 0 < L) (hn : 0 < n) (hd : 1024*L^2*d ≤ n) :
    ∃ S : Fin (L*n) → Finset (Fin (3*n)), (∀ j, (S j).card = 3) ∧
      (∀ v, (univ.filter fun j => v ∈ S j).card = L) ∧
      (∃ ω, S = Draw.row ω) ∧
      (∀ (ℓ : Fin L) v, (univ.filter fun j => (finProdFinEquiv.symm j).1 = ℓ ∧ v ∈ S j).card = 1) ∧
      IndependentTo S (2*d) := by
  have hh : ((range d).biUnion fun i => bad L n (i+1)).card <
      (univ : Finset (Draws L n)).card := by
    rw [card_univ]
    refine lt_of_le_of_lt card_biUnion_le ?_
    apply Draw.geom Fintype.card_pos (fun k => (bad L n k).card)
    intro k hk
    exact rare hn ((Nat.mul_le_mul_left _ hk).trans hd)
  obtain ⟨ω, _, hω⟩ := exists_mem_notMem_of_card_lt_card hh
  refine ⟨Draw.row (sample ω), Draw.triple _, regular ω, ⟨_, rfl⟩, once ω, ?_⟩
  by_contra hf
  have hd' : d ≤ n := (Nat.le_mul_of_pos_left d (by positivity : 0 < 1024*L^2)).trans hd
  obtain ⟨i, hi, hi'⟩ := mem_biUnion.mp (Draw.capture hd' (sample ω) hf)
  exact hω (mem_biUnion.mpr ⟨i, hi, cover ω hi'⟩)

end Paper.Layered

end Lemmata.BoundedIndependence
