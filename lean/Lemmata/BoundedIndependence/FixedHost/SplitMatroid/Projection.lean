module

public import Lemmata.BoundedIndependence.FixedHost.SplitMatroid.Oracle
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.SplitMatroid
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Any bijection between symbols and bit strings works. A right inverse
to projection onto a small set of positions lets us flip a single
bit by translating within a coset. The translations cancel in pairs.
-/
variable {m h k : ℕ} {F : Type} [_root_.Field F]

def Projects (C : Submodule F (Vec F m)) (k : ℕ) : Prop :=
  ∀ T : Finset (Fin m), T.card ≤ k → ∀ g : Vec F m, ∃ f : C, ∀ i ∈ T, f.val i = g i

variable {C : Submodule F (Vec F m)} (σ : Cube (Fin h) ≃ F)

def translated (C : Submodule F (Vec F m)) (w : Vec F m) (x : C) :=
  asWord σ (x.val + w)

theorem Projects.uniform [Fintype C] (w : Vec F m) (hC : Projects C k) :
    UniformTo (translated σ C w) k := by
  intro s hn hs
  obtain ⟨⟨j,b⟩,hj⟩ := nonempty_iff_ne_empty.mpr hn
  let T := s.image Prod.fst
  have ht : T.card ≤ k := card_image_le.trans hs
  have hj' : j ∈ T := mem_image_of_mem _ hj
  choose L hL using fun a : F => hC T ht (fun i => if i = j then a else 0)
  let π := fun a => σ (Fourth.flip b (σ.symm a))
  have hi : Function.Involutive π := by
    intro a
    simp only [π,Equiv.symm_apply_apply,Fourth.flip_twice b _,Equiv.apply_symm_apply]
  let g := fun x : C => x.val j + w j
  let τ := fun x : C => x + L (π (g x)) - L (g x)
  have he (x : C) (i : Fin m) (hu : i ∈ T) :
      (τ x).val i + w i = if i = j then π (g x) else x.val i + w i := by
    change x.val i + (L _).val i - (L _).val i + w i = _
    rw [hL _ i hu,hL _ i hu]
    by_cases h : i = j
    · simp [h,g]
    · simp [h]
  have hg (x : C) : g (τ x) = π (g x) := (he x j hj').trans (ite_eq_left rfl)
  have htau : Function.Involutive τ := by
    intro x
    change τ x + L (π (g (τ x))) - L (g (τ x)) = x
    rw [hg,hi]
    unfold τ
    abel
  apply char_zero _ _ htau.toPerm
  intro x
  change chi s (translated σ C w (τ x)) = _
  refine Eq.trans (b := chi s (Fourth.flip (j,b) (translated σ C w x))) ?_
    (by rw [Fourth.chi_flip,ite_eq_left hj])
  refine prod_congr rfl ?_
  rintro ⟨i,u⟩ hu
  have hh : i ∈ T := mem_image_of_mem _ hu
  simp only [translated,asWord,Pi.add_apply,he _ _ hh]
  by_cases h : i = j
  · subst i
    simp [Fourth.flip,asWord,π,g]
  · simp [Fourth.flip,asWord,h]

end FixedHost.Rank.SplitMatroid
