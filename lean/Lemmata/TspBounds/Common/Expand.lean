module

public import Lemmata.TspBounds.Common.Road
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity

@[expose] public section

namespace Lemmata.TspBounds

/-! Expand every leg of a tour into edges, retaining its exact cost,
endpoint parity and connectivity. This also applies to weighted roads. -/
noncomputable section
namespace TspCount.Road
open Finset
variable {V E F : Type} [DecidableEq V] [Fintype E] {G : Road V E}
variable {x y z : V} {m n : E → ℕ}

structure Leg (G : Road V E) (x y : V) (m : E → ℕ) : Prop where
  even : ∀ v, Even (G.deg m v + mark v x + mark v y)
  stable : ∀ f, G.Stable m f → (f x ↔ f y)

lemma Leg.nil (G : Road V E) (x : V) : G.Leg x x 0 := by
  refine ⟨fun v => ?_,fun _ _ => Iff.rfl⟩
  simp [deg]

lemma Leg.symm (h : G.Leg x y m) : G.Leg y x m :=
  ⟨fun v => by rw [add_right_comm]; exact h.even v,fun f hf => (h.stable f hf).symm⟩

lemma Leg.edge [DecidableEq E] (G : Road V E) (e : E) :
    G.Leg (G.src e) (G.dst e) (Pi.single e 1) := by
  refine ⟨fun v => ?_,fun f hf => hf e (by simp)⟩
  simp [deg,Pi.single_apply,ite_mul,inc,add_assoc]
  rw [Nat.even_iff]; omega

lemma Leg.of_touches [DecidableEq E] (e : E) (h : G.Touches e x y) :
    G.Leg x y (Pi.single e 1) := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .edge G e
  · exact (Leg.edge G e).symm

lemma Leg.append (h : G.Leg x y m) (k : G.Leg y z n) : G.Leg x z (m + n) := by
  constructor
  · intro v
    have a := h.even v
    have b := k.even v
    rw [deg_add]
    rw [Nat.even_iff] at a b ⊢
    omega
  · intro f hf
    exact (h.stable f (fun e he => hf e (by simp only [Pi.add_apply]; omega))).trans
      (k.stable f (fun e he => hf e (by simp only [Pi.add_apply]; omega)))

lemma of_walk {x y : V} (p : G.graph.Walk x y) :
    ∃ m, G.Leg x y m ∧ ∑ e, m e = p.length := by
  classical
  induction p with
  | nil => exact ⟨0,.nil _ _,by simp⟩
  | cons h p ih =>
    obtain ⟨m,hm,he⟩ := ih
    obtain ⟨e,het⟩ := h.2
    exact ⟨_,(Leg.of_touches e het).append hm, by
      simp [sum_add_distrib,Pi.single_apply,he,add_comm]⟩

variable [Fintype V]

lemma of_legs (C : Tour V) (l : V → E → ℕ) (hl : ∀ x, G.Leg x (C.visit x) (l x)) :
    G.Spanning (fun e => ∑ x, l x e) := by
  constructor
  · intro v
    have ht : Even (∑ x, (G.deg (l x) v + mark v x + mark v (C.visit x))) := by
      rw [even_iff_two_dvd]
      exact dvd_sum (fun x _ => even_iff_two_dvd.mp ((hl x).even v))
    rw [sum_add_distrib,sum_add_distrib,Equiv.sum_comp C.visit (mark v),Nat.even_iff] at ht
    rw [deg_sum,Nat.even_iff]
    omega
  · intro f hf
    refine C.single f (fun x => ((hl x).stable f ?_).symm)
    intro e he
    exact hf e (he.trans_le (single_le_sum (f := fun i => l i e)
      (fun _ _ => Nat.zero_le _) (mem_univ x)))

def prices (m w : E → ℕ) := ∑ e, m e * w e

omit [Fintype V] [DecidableEq V] in
lemma prices_add (m n w : E → ℕ) :
    prices (m+n) w = prices m w + prices n w := by simp [prices,add_mul,sum_add_distrib]

lemma expand (C : Tour V) (h : G.graph.Connected) :
    ∃ m, G.Spanning m ∧ ∑ e, m e = ∑ x, G.graph.dist x (C.visit x) := by
  have aux (x : V) : ∃ m, G.Leg x (C.visit x) m ∧ ∑ e, m e = G.graph.dist x (C.visit x) := by
    obtain ⟨p,hp⟩ := (h x (C.visit x)).exists_walk_length_eq_dist
    exact hp ▸ of_walk p
  choose l hl hp using aux
  exact ⟨_,of_legs C l hl,by rw [sum_comm]; exact sum_congr rfl fun x _ => hp x⟩

end TspCount.Road
