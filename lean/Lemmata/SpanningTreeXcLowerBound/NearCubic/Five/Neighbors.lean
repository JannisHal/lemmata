module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Origin

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The cost of all second endpoints at a fixed first endpoint is
linear in the moment order. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists BranchingMoment
variable {q : ℕ} {f : Finset V → ℝ} {τ u θ : ℝ} {L : Family V}

def partners (F : Finset V) (L : Family V) (x : V) :=
  F.filter fun y => x ≠ y ∧ {x,y} ∈ L

lemma pair_injective (x : V) : Function.Injective (fun y : V => ({x,y} : Finset V)) := by
  intro y z he
  change ({x,y} : Finset V) = {x,z} at he
  by_cases hy : y = x
  · subst y
    have hz : z ∈ ({x,x} : Finset V) := he.symm ▸ (show z ∈ ({x,z} : Finset V) by simp)
    simpa [eq_comm] using hz
  have hz : y ∈ ({x,z} : Finset V) := he ▸ (show y ∈ ({x,y} : Finset V) by simp)
  simpa [hy] using hz

lemma partners_bill (F : Finset V) (x : V) (hθ : 0 < θ) (L : Family V) :
    (partners F L x).card*θ^2 ≤ bill L θ := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum_of_injOn (fun y : V => ({x,y} : Finset V)) (pair_injective x).injOn
  · rintro D h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hy).2.2
  · exact fun _ hy => by rw [Finset.card_pair (mem_filter.mp hy).2.1]
  · exact fun _ _ _ => by positivity

lemma single_bill (F : Finset V) (hθ : 0 < θ) (L : Family V) :
    (F.filter fun y => {y} ∈ L).card*θ ≤ bill L θ := by
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum_of_injOn (fun y : V => ({y} : Finset V))
    (show Function.Injective (fun y : V => ({y} : Finset V)) from
      fun _ _ h => singleton_inj.mp h).injOn
  · rintro D h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp hy).2
  · exact fun _ _ => by simp
  · exact fun _ _ _ => by positivity

def firstPairs (G : Finset V) (f : Finset V → ℝ) (d : ℕ) (τ u : ℝ) (x : V) :=
  G.filter fun y => x ≠ y ∧ direct G f d τ u {x,y}

lemma direct_bound (G : Finset V) (x : V) (hq : 0 < q) (hf : ∀ X, 0 ≤ f X)
    (hf' : ∀ X, f X ≤ 1) (hτ : (2:ℝ)^d * (1/4)^q ≤ τ) :
    (firstPairs G f d τ u x).card * base q ≤ 16*(1000*u)^2 := by
  let A := firstPairs G f d τ u x
  by_cases ha : A = ∅
  · rw [show firstPairs G f d τ u x = ∅ from ha, card_empty,Nat.cast_zero,zero_mul]
    positivity
  obtain ⟨z,hz⟩ := nonempty_iff_ne_empty.mpr ha
  have hl := le_of_mul_le_mul_left (hτ.trans (mem_filter.mp hz).2.2.1.le) (by positivity)
  have hp : 0 < mean G f := lt_of_lt_of_le (by positivity) hl
  let g := fun W => f W * sign x W
  have hg : ∀ X, |g X| ≤ f X := by
    intro X
    by_cases hX : x ∈ X <;> simp [g,sign,hX,abs_of_nonneg (hf X)]
  have he (y : V) (hy : y ∈ A) : fourier G f {x,y} = fourier G g {y} := by
    have hn := (mem_filter.mp hy).2.1
    simp [fourier,g,chi,hn,mul_assoc]
  have hsum : (∑ y ∈ A, (mean G f)^2*base q) ≤ (1000*u)^2 * squareMass G q g := by
    rw [squareMass,mul_sum]
    refine sum_le_sum_of_injOn (fun y : V => ({y} : Finset V))
      (show Function.Injective (fun y : V => ({y} : Finset V)) from
        fun _ _ h => singleton_inj.mp h).injOn ?_ ?_ (fun _ _ _ => by unfold rho; positivity)
    · intro D hD
      obtain ⟨y,hy,rfl⟩ := mem_image.mp hD
      exact mem_powerset.mpr (singleton_subset_iff.mpr (mem_filter.mp hy).1)
    · intro y hy
      have hs := pow_le_pow_left₀ hp.le (mem_filter.mp hy).2.2.2.le 2
      rw [he y hy,mul_pow,sq_abs] at hs
      rw [card_singleton,pow_one,weight_eq]
      linarith [mul_le_mul_of_nonneg_right hs (by unfold rho; positivity : 0 ≤ rho q)]
  rw [sum_const,nsmul_eq_mul] at hsum
  have hh := hsum.trans (mul_le_mul_of_nonneg_left (signed_bound G hq hg hf' hl) (sq_nonneg _))
  apply le_of_mul_le_mul_left _ (pow_pos hp 2)
  change (mean G f)^2*(A.card*base q) ≤ _
  linarith

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
