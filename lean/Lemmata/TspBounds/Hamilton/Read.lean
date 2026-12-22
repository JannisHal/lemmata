module

public import Lemmata.TspBounds.Hamilton.Network

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

/-! Reading a cyclic assignment on the open part. The cyclic model
puts no restrictions on the bits at its cut ends, so every global
pattern contributes to the partition function estimated above. -/
noncomputable section
namespace Hamilton.Layout
open Finset TspCount Row
open FixedHost.Rank (Cube)
open scoped BigOperators
variable {n d K : ℕ} (A : Layout n d K)

def tick (j : Fin (steps+1)) : Level steps :=
  finSumFinEquiv.symm (⟨j.val, by unfold tails; omega⟩ : Fin (steps+tails))

lemma tick_now (j : Fin steps) : tick j.castSucc = Sum.inl j :=
  finSumFinEquiv.symm_apply_apply (Sum.inl j)

lemma tick_after (j : Fin steps) : tick j.succ = advance (.inl j) := by
  apply finSumFinEquiv.injective
  rw [tick,Equiv.apply_symm_apply,advance,cycle_val]
  have h : j.val < steps+7 := by omega
  exact (finRotate_of_lt h).symm

def trace (z : Cube (Port (Place steps n))) : Path steps n :=
  fun j v => z (A.index.symm (tick j,v))

def injectSite (i : Site steps n) : Place steps n := (.inl i.1,i.2)

lemma injective : Function.Injective (injectSite (n := n)) := by
  rintro ⟨i,j⟩ ⟨k,a⟩
  simp [injectSite]

lemma at_in (z : Cube (Port (Place steps n))) (i : Site steps n) :
    gather z (injectSite i) = input A.ω (A.trace z) i := by
  have he (c : Fin 3) : A.trace z i.1.castSucc (A.ω i.1 (i.2,c)) = z (injectSite i,c) := by
    rw [trace,tick_now]
    exact congrArg z (A.index.symm_apply_apply (injectSite i,c))
  exact Prod.ext (he 0).symm (Prod.ext (he 1).symm (he 2).symm)

lemma at_out (z : Cube (Port (Place steps n))) (i : Site steps n) :
    gather (z ∘ A.net.next) (injectSite i) = output A.ω (A.trace z) i := by
  have he (c : Fin 3) : A.trace z i.1.succ (A.ω i.1 (i.2,c)) = z (A.next (injectSite i,c)) := by
    rw [trace,tick_after]
    apply congrArg z
    apply A.index.symm_apply_eq.mpr
    rw [A.next_index]
    rfl
  exact Prod.ext (he 0).symm (Prod.ext (he 1).symm (he 2).symm)

lemma at_flips (v : Word n) (i : Site steps n) :
    A.net.flips (A.net.no v) (injectSite i) = translated (shifts A.ω v) A.r i := by
  change orient (A.r i).1 (A.r i).2.2 (((A.r i).1 ^^ (A.r i).2.1) ^^ shifts A.ω v i) =
    twist (shifts A.ω v i) (A.r i)
  exact (by decide +kernel : ∀ a : Bits, ∀ c : Bool, orient a.1 a.2.2 ((a.1 ^^ a.2.1) ^^ c) = twist c a) (A.r i) _

lemma at_row (v : Word n) (z : Cube (Port (Place steps n))) (i : Site steps n) :
    A.net.pattern (A.net.no v) z (injectSite i) =
    plugs (translated (shifts A.ω v) A.r i) (input A.ω (A.trace z) i) (output A.ω (A.trace z) i) := by
  rw [Network.pattern,A.at_in,A.at_out,A.at_flips]

theorem row_lower (v : Word n) (z : Cube (Port (Place steps n))) :
    target*n < A.net.rowCost v z := by
  have hh := A.hard v (A.trace z)
  refine hh.trans_le ?_
  unfold Network.rowCost
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (univ.image injectSite))
    (fun _ _ _ => Nat.zero_le _))
  rw [sum_image injective.injOn]
  simp only [A.at_row,score]
  exact le_rfl

end Hamilton.Layout
