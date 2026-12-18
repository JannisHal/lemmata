module

public import Lemmata.BoundedIndependence.FixedHost.Count
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Stability under translation, a power certificate, and a finite metric
    gap for the new guarded transfer. -/
namespace FixedHost
open Finset
variable {V J X : Type} [DecidableEq V] [DecidableEq J] [DecidableEq X]
    [Fintype V] [Fintype J] [Fintype X]

lemma tv_xor (l : List Bool) (x : Bool) : tv (l.map (· ^^ x)) = tv l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases l with
    | nil => rfl
    | cons b l =>
      have he : mismatch (a ^^ x) (b ^^ x) = mismatch a b := by
        cases a <;> cases b <;> cases x <;> decide
      rw [List.map_cons,List.map_cons,tv,tv,he]
      exact congrArg (mismatch a b + ·) ih

section
omit [Fintype V] [DecidableEq V]

def parity (s : Finset V) (x : V → Bool) : Bool :=
  decide ((∑ v ∈ s, (x v).toNat) % 2 = 1)

lemma parity_nat (s : Finset V) (x : V → Bool) :
    (parity s x).toNat = (∑ v ∈ s, (x v).toNat) % 2 := by
  unfold parity
  by_cases h : (∑ v ∈ s, (x v).toNat) % 2 = 1 <;> simp [h]
  omega

lemma sum_xor (s : Finset V) (x y : V → Bool) :
    parity s (fun v => x v ^^ y v) = (parity s x ^^ parity s y) := by
  classical
  have he : (∑ v ∈ s, (x v ^^ y v).toNat) % 2 =
      ((∑ v ∈ s, (x v).toNat) + ∑ v ∈ s, (y v).toNat) % 2 := by
    rw [← sum_add_distrib]
    refine sum_parity ?_
    intro v _
    cases x v <;> cases y v <;> decide
  unfold parity
  rw [he,Nat.add_mod]
  generalize ha : (∑ v ∈ s, (x v).toNat) % 2 = a
  generalize hb : (∑ v ∈ s, (y v).toNat) % 2 = b
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;> decide

lemma satisfies_iff (s : Finset V) (b : Bool) (x : V → Bool) :
    satisfies s b x ↔ parity s x = b := by
  unfold satisfies
  rw [← parity_nat]
  cases parity s x <;> cases b <;> decide

end

namespace Ordered
variable (A : Ordered V J)

def rhs (b : J → Bool) (y : V → Bool) (j : J) : Bool := b j ^^ parity (A.vars j) y

lemma shift_score (x : J → V → Bool) (y : V → Bool) :
    A.score (fun j v => x j v ^^ y v) = A.score x := by
  refine sum_congr rfl ?_
  intro v _
  simpa only [words,List.map_map,Function.comp_apply,Function.comp_def]
    using tv_xor (A.words x v) (y v)

lemma Far.shift {A : Ordered V J} {b : J → Bool} {r : ℕ} (h : A.Far b r) (y : V → Bool) :
    A.Far (A.rhs b y) r := by
  intro x hx
  rw [← A.shift_score x y]
  refine h _ ?_
  intro j
  rw [satisfies_iff,sum_xor,(satisfies_iff _ _ _).mp (hx j)]
  simp [rhs]

lemma slots_of_triples (h : ∀ j, (A.vars j).card = 3) : A.slots = 3 * Fintype.card J := by
  have he := A.sum_slots (fun _ _ => 1)
  simp [h] at he
  simpa [slots,Nat.mul_comm] using he

theorem power_test : (2:ℕ)^3 * 17^9000 < 2^3000 * 16^8448 := by decide +kernel

theorem far_coset (n : ℕ) (hn : 0 < n) (hv : Fintype.card V = 3*n)
    (hj : Fintype.card J = 3000*n) (ht : ∀ j, (A.vars j).card = 3) :
    ∃ b, ∀ y, A.Far (A.rhs b y) (552*n) := by
  have hw : A.slots = 9000*n := by rw [A.slots_of_triples ht,hj]; omega
  have he : 2^Fintype.card V * (16+1)^A.slots <
      2^Fintype.card J * 16^(A.slots-552*n) := by
    rw [hv,hj,hw,show 9000*n-552*n = 8448*n by omega]
    have h := Nat.pow_lt_pow_left power_test hn.ne'
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul] at h
    exact h
  obtain ⟨b,hb⟩ := A.missing (by decide : 16 > 0) he
  exact ⟨b,hb.shift⟩

end Ordered

/-- 81003*n+2 cities before padding, at most 81002 extra.
    α = 1.0034 and η = 1/10000. -/
theorem Strips.metric_bound {A : Ordered V J} (L : Strips A X)
    (n : ℕ) (hn : 1000 ≤ n) (hv : Fintype.card V = 3*n)
    (hj : Fintype.card J = 3000*n) (ht : ∀ j, (A.vars j).card = 3)
    (hN : Fintype.card X ≤ 81003*n+81004) :
    ∃ b, ∀ y, ∀ C : Circuit X,
      2*10034*(10000*Fintype.card X+3000*n) ≤
        10000*10000*C.twiceCost (L.pricing (A.rhs b y)) := by
  obtain ⟨b,hb⟩ := A.far_coset n (by omega) hv hj ht
  refine ⟨b,?_⟩
  intro y C
  obtain ⟨z,hz,hk⟩ := L.tour_decode (A.rhs b y) C
  have := hb y z hz
  omega

end FixedHost
