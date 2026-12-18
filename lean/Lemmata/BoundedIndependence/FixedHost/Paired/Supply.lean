module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Shuffles
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Any dependency visits an even number of rows and uses at most half
as many values in each color. The shuffling estimate and a geometric
union bound exclude dependencies of all lengths up to twice d.
-/

namespace Layered
variable {H : Type} [Fintype H] [DecidableEq H] {l n d : ℕ}

lemma capture (hd : d ≤ n) (ω : Draws H l n) (hf : ¬IndependentTo (system ω) (2*d)) :
    ω ∈ (range d).biUnion fun i => dangerous H l n (i+1) := by
  unfold IndependentTo at hf
  push Not at hf
  obtain ⟨s,hne,hsize,hf⟩ := hf
  have he (c : Color) (v : Fin n) : Even (s.filter fun j => ω (c,j.1) j.2 = v).card := by
    have hh := Nat.not_odd_iff_even.mp (hf (c,v))
    simpa only [active] using hh
  have hs : Even s.card := by
    have h := Finset.even_sum (s := univ) _ (fun v _ => he 0 v)
    rwa [sum_card_fiberwise_eq_card_filter s univ (fun j => ω (0,j.1) j.2),
      filter_eq_self.mpr (by simp)] at h
  obtain ⟨k,hk⟩ := hs
  have hp := card_pos.mpr hne
  cases k with
  | zero => omega
  | succ i =>
    have hk' : s.card = 2*(i+1) := by omega
    choose B hB hm using fun c => Draw.enclose s (fun j => ω (c,j.1) j.2) (he c) hk' (by omega)
    refine mem_biUnion.mpr ⟨i,mem_range.mpr (by omega),?_⟩
    refine mem_biUnion.mpr ⟨s,mem_powersetCard.mpr ⟨subset_univ _,hk'⟩,?_⟩
    refine mem_biUnion.mpr ⟨B,Fintype.mem_piFinset.mpr (fun c =>
      mem_powersetCard.mpr ⟨subset_univ _,hB c⟩),?_⟩
    refine Fintype.mem_piFinset.mpr ?_
    rintro ⟨c,z⟩
    exact Packing.fits_mem _ _ _ (fun u hu => hm c (z,u) (mem_filter.mp hu).2)

theorem supply [Nonempty H] (hl : 0 < l) (hn : 0 < n)
    (hd : 1024*(width H l)^2*d ≤ n) :
    ∃ ω : Draws H l n, IndependentTo (system ω) (2*d) := by
  have hh : ((range d).biUnion fun i => dangerous H l n (i+1)).card <
      (univ : Finset (Draws H l n)).card := by
    rw [card_univ]
    refine lt_of_le_of_lt card_biUnion_le ?_
    apply Draw.geom Fintype.card_pos (fun k => (dangerous H l n k).card)
    intro k hk
    exact unlikely hn ((Nat.mul_le_mul_left _ hk).trans hd)
  obtain ⟨ω,_,hω⟩ := exists_mem_notMem_of_card_lt_card hh
  refine ⟨ω,?_⟩
  have hpos : 0 < 1024*(width H l)^2 := by unfold width; positivity
  have hd' : d ≤ n := (Nat.le_mul_of_pos_left d hpos).trans hd
  by_contra hf
  exact hω (capture hd' ω hf)

end Layered

end FixedHost.Rank.Paired
