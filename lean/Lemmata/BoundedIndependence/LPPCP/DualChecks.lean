module

public import Lemmata.BoundedIndependence.LPPCP.Coset
public import Lemmata.BoundedIndependence.LPPCP.Noise

/-! A binary linear image of length M is the common zero set of at most M parity
checks, regardless of its input dimension. A separating character is obtained by
Fourier inversion; each new check cuts the remaining candidates in half. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset
namespace LPPCP
variable {n m M : ℕ} {v : Cube n → Cube M}

def passes (H : Finset (Mask M)) (z : Cube M) : Prop := ∀ S ∈ H, parity S z = false

private lemma dual_separates (hv : ∀ x y, v (xor x y) = xor (v x) (v y))
    (h₀ : v (zeroWord n) = zeroWord M) {z : Cube M} (hz : z ∉ Set.range v) :
    ∃ S : Mask M, (∀ y, parity S (v y) = false) ∧ parity S z = true := by
  classical
  let f : Cube M → ℝ := fun w => if w ∈ Set.range v then 1 else 0
  have htrans (y : Cube n) (w : Cube M) : f (xor (v y) w) = f w := by
    have he : xor (v y) w ∈ Set.range v ↔ w ∈ Set.range v := by
      constructor
      · rintro ⟨x,hx⟩; exact ⟨xor y x, by rw [hv,hx,xor_cancel]⟩
      · rintro ⟨x,rfl⟩; exact ⟨xor y x, hv _ _⟩
    simp only [f,he]
  have hann (S : Mask M) (hS : hat f S ≠ 0) (y : Cube n) : parity S (v y) = false := by
    let e : Cube M ≃ Cube M := ⟨xor (v y), xor (v y), xor_cancel _, xor_cancel _⟩
    have he : (U M).avg (fun w => f (xor (v y) w) * chi S (xor (v y) w)) = hat f S :=
      Fintype.sum_equiv e _ _ fun _ => rfl
    simp only [htrans,chi_xor, mul_left_comm (f _) (chi _ (v y)), Law.smul] at he
    have h : chi S (v y) * hat f S = 1 * hat f S := by rw [one_mul]; exact he
    apply bit_inj; rw [bit_parity,mul_right_cancel₀ hS h]; rfl
  by_contra! h
  have he : f z = f (zeroWord M) := by
    rw [← inversion f]; apply sum_congr rfl; intro S _
    by_cases hS : hat f S = 0
    · simp [hS]
    have hp : parity S z = false := by simpa using h S (hann S hS)
    rw [← bit_parity,hp]; simp [zeroWord,chi,bit]
  have hin : zeroWord M ∈ Set.range v := ⟨_,h₀⟩
  simp only [f,ite_eq_right hz,ite_eq_left hin] at he; norm_num at he

private lemma cut_half (W : Finset (Cube M)) (hW : ∀ x ∈ W, ∀ y ∈ W, xor x y ∈ W)
    {z : Cube M} (hz : z ∈ W) {S : Mask M} (hs : parity S z = true) :
    2 * (W.filter (fun x => parity S x = false)).card ≤ W.card := by
  let A := W.filter (fun x => parity S x = false)
  let e : Cube M ↪ Cube M := ⟨xor z, Function.LeftInverse.injective (g := xor z) (xor_cancel z)⟩
  have hd : Disjoint A (A.map e) := by
    rw [disjoint_left]
    intro x hx hx'
    obtain ⟨y,hy,rfl⟩ := mem_map.mp hx'
    have h : parity S (xor z y) = false := (mem_filter.mp hx).2
    rw [parity_xor,hs,(mem_filter.mp hy).2] at h; contradiction
  have hu : A ∪ A.map e ⊆ W := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · exact (mem_filter.mp hx).1
    · obtain ⟨y,hy,rfl⟩ := mem_map.mp hx
      exact hW z hz y (mem_filter.mp hy).1
  have h := card_le_card hu
  rw [card_union_of_disjoint hd,card_map,← two_mul] at h
  exact h

private lemma build_checks (hv : ∀ x y, v (xor x y) = xor (v x) (v y))
    (h₀ : v (zeroWord n) = zeroWord M) (k : ℕ) (W : Finset (Cube M))
    (hW : ∀ x ∈ W, ∀ y ∈ W, xor x y ∈ W) (hin : ∀ y, v y ∈ W) (hc : W.card ≤ 2^k) :
    ∃ H : Finset (Mask M), H.card ≤ k ∧ ∀ z ∈ W, passes H z ↔ z ∈ Set.range v := by
  classical
  induction k generalizing W with
  | zero =>
    refine ⟨∅,by simp,fun z hz => ?_⟩
    have he := card_le_one.mp (by simpa using hc) z hz (v (zeroWord n)) (hin (zeroWord n))
    exact iff_of_true (by simp [passes]) ⟨_,he.symm⟩
  | succ k ih =>
    by_cases hall : ∀ z ∈ W, z ∈ Set.range v
    · exact ⟨∅,by simp,fun z hz => iff_of_true (by simp [passes]) (hall z hz)⟩
    push Not at hall
    obtain ⟨z,hz,hz'⟩ := hall
    obtain ⟨S,hS,hs⟩ := dual_separates hv h₀ hz'
    let A := W.filter (fun x => parity S x = false)
    have hA : ∀ x ∈ A, ∀ y ∈ A, xor x y ∈ A := by
      intro x hx y hy
      obtain ⟨hx,hx'⟩ := mem_filter.mp hx
      obtain ⟨hy,hy'⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hW x hx y hy, by rw [parity_xor,hx',hy']; rfl⟩
    have hA' (y) : v y ∈ A := mem_filter.mpr ⟨hin y,hS y⟩
    have hcard : A.card ≤ 2^k := by
      have he : 2*A.card ≤ 2^(k+1) := (cut_half W hW hz hs).trans hc
      rw [pow_succ] at he; omega
    obtain ⟨H,hH,he⟩ := ih A hA hA' hcard
    refine ⟨insert S H,(card_insert_le ..).trans (Nat.succ_le_succ hH),fun x hx => ?_⟩
    simp only [passes,forall_mem_insert]
    constructor
    · rintro ⟨hx',h⟩; exact (he _ (mem_filter.mpr ⟨hx,hx'⟩)).mp h
    · rintro ⟨y,rfl⟩; exact ⟨hS y,(he _ (hA' y)).mpr ⟨y,rfl⟩⟩

/-- The membership predicate used by the verifier can be presented using at most
`M` checks, each reading at most `M` bits, even for an arbitrarily large `n`. -/
theorem dual_checks (A : System n m) (B : System m M) :
    ∃ H : Finset (Mask M), H.card ≤ M ∧ ∀ z, passes H z ↔ z ∈ Set.range (eval B ∘ eval A) := by
  obtain ⟨H,hH,he⟩ := build_checks (v := eval B ∘ eval A) (by simp) (by simp) M univ
    (by simp) (by simp) (by simp [Cube])
  exact ⟨H,hH,fun z => he _ (mem_univ z)⟩
end LPPCP
