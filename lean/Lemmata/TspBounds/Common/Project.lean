module

public import Lemmata.TspBounds.Common.Padding
public import Lemmata.TspBounds.Common.Weighted

@[expose] public section

namespace Lemmata.TspBounds

/-! A cyclic order of the padded cities gives a spanning even multiset
on the original road by projecting its legs onto the old vertices. -/
noncomputable section
namespace TspCount.Road
open Finset
variable {V E W : Type} [DecidableEq V] [Fintype W] [Fintype E] {G : Road V E} {w : E → ℕ}

lemma of_legs_onto (C : Tour W) (π : W → V) (hs : Function.Surjective π)
    (l : W → E → ℕ) (hl : ∀ x, G.Leg (π x) (π (C.visit x)) (l x)) :
    G.Spanning (fun e => ∑ x, l x e) := by
  constructor
  · intro v
    have ht : Even (∑ x, (G.deg (l x) v + mark v (π x) + mark v (π (C.visit x)))) := by
      rw [even_iff_two_dvd]
      exact dvd_sum (fun x _ => even_iff_two_dvd.mp ((hl x).even v))
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp C.visit (fun x => mark v (π x)),
      Nat.even_iff] at ht
    rw [deg_sum,Nat.even_iff]
    omega
  · intro f hf a b
    obtain ⟨x,rfl⟩ := hs a
    obtain ⟨y,rfl⟩ := hs b
    refine C.single (f ∘ π) (fun u => ((hl u).stable f ?_).symm) x y
    intro e he
    exact hf e (he.trans_le (single_le_sum (f := fun i => l i e)
      (fun _ _ => Nat.zero_le _) (mem_univ u)))

lemma project_walk (h : Routes (G.links w)) (C : Tour W) (π : W → V)
    (hs : Function.Surjective π) {D : W → W → ℝ}
    (hD : ∀ x y, G.distance w (π x) (π y) ≤ D x y) :
    ∃ m, G.Spanning m ∧ (prices m w : ℝ) ≤ C.cost D := by
  classical
  choose l hl hp using fun x => path_leg (attained h (π x) (π (C.visit x)))
  refine ⟨_,of_legs_onto C π hs l hl,?_⟩
  have he : prices (fun e => ∑ x, l x e) w = ∑ x, prices (l x) w := by
    simp only [prices,sum_mul]
    rw [sum_comm]
  rw [he,Nat.cast_sum]
  exact sum_le_sum fun x _ => (hp x).trans_le (hD _ _)

lemma project_padding [Fintype V] {q : ℕ} (h : Routes (G.links w)) (v : V)
    (C : Tour (Pad.More V q)) :
    ∃ m, G.Spanning m ∧ (prices m w : ℝ) ≤ C.cost (Pad.extend v (G.distance w)) :=
  project_walk h C (Pad.project v) (fun x => ⟨.inl x,rfl⟩) (Pad.projected _ _)

end TspCount.Road
