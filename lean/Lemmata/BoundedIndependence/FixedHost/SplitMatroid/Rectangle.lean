module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Matroid
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
A binary generator table with independent entries. If a nonempty
parity is tested on k distinct rows, exactly a 2^(-k) fraction of
tables have zero in all tests. The statement also works transposed.
-/
variable {I V : Type} [DecidableEq I] [DecidableEq V] [Fintype I] [Fintype V]

def kernel (s : Finset V) := univ.filter (fun x : Cube V => parity s x = false)

lemma balanced {s : Finset V} (hs : s ≠ ∅) :
    (kernel s).card * 2 = Fintype.card (Cube V) := by
  obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hs
  have he : (kernel s).card = (kernel s)ᶜ.card := by
    refine card_equiv (Fourth.flip_twice i).toPerm ?_
    intro x
    change x ∈ kernel s ↔ Fourth.flip i x ∈ (kernel s)ᶜ
    simp [kernel,Paired.parity_flip,hi]
  rw [mul_two,← card_compl_add_card (kernel s)]
  omega

abbrev Table (I V : Type) := I → Cube V

def avoid (r : Finset I) (s : Finset V) : Finset (Table I V) :=
  Fintype.piFinset fun i => if i ∈ r then kernel s else univ

lemma avoid_iff {r : Finset I} {s : Finset V} (A : Table I V) :
    A ∈ avoid r s ↔ ∀ i ∈ r, parity s (A i) = false := by
  simp only [avoid,Fintype.mem_piFinset]
  constructor
  · intro h i hi
    have := h i
    simpa [hi,kernel] using this
  · intro h i
    by_cases hi : i ∈ r <;> simp [hi,kernel,h]

lemma count (r : Finset I) {s : Finset V} (hs : s ≠ ∅) :
    (avoid r s).card * 2^r.card = Fintype.card (Table I V) := by
  have he : (∏ i : I, if i ∈ r then (2:ℕ) else 1) = 2^r.card := by
    rw [← prod_filter]
    simp
  rw [avoid,Fintype.card_piFinset,← he,← prod_mul_distrib]
  have h (i : I) : (if i ∈ r then kernel s else univ).card *
      (if i ∈ r then 2 else 1) = Fintype.card (Cube V) := by
    by_cases hi : i ∈ r <;> simp [hi,balanced hs]
  simp only [h,prod_const,card_univ,Table,Fintype.card_fun]

def swap (I V : Type) : Table I V ≃ Table V I where
  toFun A v i := A i v
  invFun A i v := A v i
  left_inv _ := rfl
  right_inv _ := rfl

def avoidCol (s : Finset V) (r : Finset I) : Finset (Table I V) :=
  (avoid s r).map (swap I V).symm.toEmbedding

lemma count_col (s : Finset V) {r : Finset I} (hr : r ≠ ∅) :
    (avoidCol s r).card * 2^s.card = Fintype.card (Table I V) := by
  rw [avoidCol,card_map,count _ hr]
  exact Fintype.card_congr (swap I V).symm

lemma col_iff {s : Finset V} {r : Finset I} (A : Table I V) :
    A ∈ avoidCol s r ↔ ∀ v ∈ s, parity r (fun i => A i v) = false := by
  rw [avoidCol,mem_map]
  constructor
  · rintro ⟨B,hB,rfl⟩
    exact (avoid_iff B).mp hB
  · exact fun h => ⟨swap I V A,(avoid_iff _).mpr h,rfl⟩

end FixedHost.Rank.SplitMatroid
