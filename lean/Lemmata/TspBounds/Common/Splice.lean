module

public import Lemmata.TspBounds.Common.Components
public import Lemmata.TspBounds.Common.Cuts

@[expose] public section

namespace Lemmata.TspBounds

/-! Splice one designated unit edge from each even component. A cut
invariant after splicing is first invariant on each old component
by even parity, then invariant everywhere by the cyclic shift. -/
noncomputable section
namespace TspCount
open Finset
variable {I V E : Type} [DecidableEq I]

def rotate (J : Finset I) : Equiv.Perm I :=
  Equiv.Perm.ofSubtype (cycle (Fintype.equivFin ↥J))

lemma rotate_fixed (J : Finset I) (i : I) (h : i ∉ J) : rotate J i = i :=
  Equiv.Perm.ofSubtype_apply_of_not_mem _ h

lemma rotate_constant (J : Finset I) (f : I → Prop)
    (h : ∀ i ∈ J, f (rotate J i) ↔ f i) {i j : I} (hi : i ∈ J) (hj : j ∈ J) :
    f i ↔ f j := by
  refine single_cycle (Fintype.equivFin ↥J) (fun a => f a.val) ?_ ⟨i,hi⟩ ⟨j,hj⟩
  intro a
  simpa only [rotate,Equiv.Perm.ofSubtype_apply_coe] using h a a.property

namespace Road
variable [Fintype V] {G T : Road V E} {m : E → ℕ} {tip : I → E} {J : Finset I}

structure Marks (G : Road V E) (m : E → ℕ) (tip : I → E) (J : Finset I) : Prop where
  cover : ∀ x, ∃ i ∈ J, G.part m x = G.part m (G.src (tip i))
  unique : ∀ i ∈ J, ∀ j ∈ J, G.part m (G.src (tip i)) = G.part m (G.src (tip j)) → i = j

structure Shift (G T : Road V E) (tip : I → E) (J : Finset I) : Prop where
  src : ∀ i ∈ J, T.src (tip i) = G.src (tip (rotate J i))
  dst : ∀ e, T.dst e = G.dst e
  fix : ∀ e, (∀ i ∈ J, e ≠ tip i) → T.src e = G.src e

variable [DecidableEq V] [Fintype E]

theorem splice (mark : G.Marks m tip J) (move : G.Shift T tip J)
    (h : ∀ x, Even (G.deg m x)) (unit : ∀ i ∈ J, m (tip i) = 1) :
    T.Linked m := by
  intro f hf
  have keep (e : E) (he : 0 < m e) (hfix : ∀ i ∈ J, e ≠ tip i) :
      f (G.src e) ↔ f (G.dst e) := by
    simpa only [move.fix e hfix,move.dst] using hf e he
  have hh (i : I) (hi : i ∈ J) : f (G.src (tip i)) ↔ f (G.dst (tip i)) := by
    let B := G.part m (G.src (tip i))
    let g (v : V) := f v ∧ G.part m v = B
    have hg : g (G.src (tip i)) ↔ g (G.dst (tip i)) := by
      refine no_single h g (tip i) (unit i hi) ?_
      intro e hn he
      simp only [g,← part_edge (G := G) e he]
      by_cases hb : G.part m (G.src e) = B
      · exact and_congr_left' (keep e he fun j hj eq => by
          subst e
          exact hn (congrArg tip (mark.unique j hj i hi hb)))
      · simp [hb]
    have hi' : 0 < m (tip i) := by rw [unit i hi]; decide
    simpa only [g,← part_edge (G := G) _ hi',B,and_true] using hg
  have ho : G.Stable m f := by
    intro e he
    by_cases hfix : ∀ i ∈ J, e ≠ tip i
    · exact keep e he hfix
    push Not at hfix
    obtain ⟨i,hi,rfl⟩ := hfix
    exact hh i hi
  have ha (i : I) (hi : i ∈ J) : f (G.src (tip (rotate J i))) ↔ f (G.src (tip i)) := by
    have ht := hf (tip i) (by rw [unit i hi]; decide)
    rw [move.src i hi,move.dst] at ht
    exact ht.trans (hh i hi).symm
  intro x y
  obtain ⟨i,hi,hx⟩ := mark.cover x
  obtain ⟨j,hj,hy⟩ := mark.cover y
  exact (part_eq.mp hx f ho).trans ((rotate_constant J (fun i => f (G.src (tip i))) ha hi hj).trans
    (part_eq.mp hy f ho).symm)

end Road
end TspCount
