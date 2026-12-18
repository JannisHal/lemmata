module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Trail
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Every path has a loose end or closes to a long cycle. Charge the
former to the permitted loose switches and the latter to the length.
-/
namespace Matching
variable {E H : Type} [DecidableEq E] [Group H] {M : Matching E} {g : ℕ}

structure Projection (M : Matching E) (A : Alphabet H g) where
  color : E → Color
  coord : Side E → H
  turn : ∀ a, coord (other a) = coord a * A.step (color a.1,false)
  link : ∀ {a b}, M.join a b →
    A.Join (color a.1) (color b.1) (coord a) (coord b)

structure Charge (M : Matching E) (g : ℕ) (f : E → ℕ) : Prop where
  single : ∀ ⦃a b S⦄, M.Trail a b S → M.Closed S → g ≤ ∑ i ∈ S, f i

namespace Projection
variable {A : Alphabet H g} (P : M.Projection A)

lemma travel {a b : Side E} {S : Finset E} (h : M.Trail a b S) :
    A.Journey S.card (P.color a.1) (P.color b.1) (P.coord a) (P.coord b) := by
  induction h with
  | tile a =>
    rw [card_singleton]
    exact .one (P.turn a)
  | glue _ _ hl hd i j =>
    rw [card_union_of_disjoint hd]
    exact i.glue j (P.link hl)

include P in
lemma charge (ends : E → ℕ) (he : ∀ b : Side E, (∀ a, ¬M.join b a) → 1 ≤ ends b.1) :
    M.Charge g (fun i => 2+g*ends i) := by
  constructor
  intro a b S h hs
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum]
  by_cases hj : ∃ i, M.join b i
  · obtain ⟨i,hi⟩ := hj
    have hh := (P.travel h).close (P.link (closes hs h hi))
    omega
  · push Not at hj
    have hh := (he b hj).trans (single_le_sum (f := ends) (fun _ _ => Nat.zero_le _)
      h.ends.2.1)
    exact le_add_left (Nat.le_mul_of_pos_right _ hh)

end Projection

/-- Eliminate one component at a time. The client can build the list
of cities in the same induction, paying one join per component. -/
theorem assemble {f : E → ℕ} (h : M.Charge g f) (C : Finset E → ℕ → Prop)
    (base : C ∅ 0)
    (attach : ∀ {S T a b n}, M.Trail a b S → Disjoint S T → C T n → C (S ∪ T) (n+1))
    (U : Finset E) (hu : M.Closed U) :
    ∃ n, C U n ∧ g*n ≤ ∑ i ∈ U, f i := by
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl|hn
    · exact ⟨0,base,by simp⟩
    obtain ⟨S,a,b,t,hl⟩ := M.maximal hn
    have hs := hl.closed hu t
    have hlt : U \ S ⊂ U := by
      refine ⟨sdiff_subset,fun hh => ?_⟩
      exact (mem_sdiff.mp (hh (hl.1 t.ends.1))).2 t.ends.1
    obtain ⟨n,hc,hb⟩ := ih (U \ S) hlt (hu.remove hs)
    have hd : Disjoint S (U \ S) := disjoint_sdiff_self_right
    have he : S ∪ U \ S = U := union_sdiff_of_subset hl.1
    refine ⟨n+1,he ▸ attach t hd hc,?_⟩
    have hh := sum_union hd (f := f)
    rw [he] at hh
    rw [Nat.mul_succ]
    have := h.single t hs
    omega

end Matching

end FixedHost.Rank.Paired
