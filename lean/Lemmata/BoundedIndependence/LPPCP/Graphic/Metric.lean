module

public import Lemmata.BoundedIndependence.LPPCP.Graphic.Graph

/-! Connectedness and the cross-input replacement of each single edge by
at most eleven edges. Neither assertion requires any yes/no promise. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Finset SimpleGraph
open scoped Classical
namespace LPPCP.Graphic.Network
open Core
variable {A R : Type} (P : Network A R) (s : A → Bool)

lemma walk_to (l : Link A R) (i : P.Ix l) :
    ∃ w : (P.graph s).Walk (P.atCore (P.port l false)) (P.mid l i), w.length = i.val+1 := by
  induction i using Fin.induction with
  | zero => exact ⟨(P.port_edge s l false).toWalk,rfl⟩
  | succ i ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨w.concat (P.along s (i := i.castSucc) (j := i.succ) rfl),by rw [Walk.length_concat,hw]; rfl⟩

lemma walk_link (l : Link A R) :
    ∃ w : (P.graph s).Walk (P.atCore (P.port l false)) (P.atCore (P.port l true)),
      w.length = P.n l+2 := by
  obtain ⟨w,hw⟩ := P.walk_to s l (P.stop l true)
  exact ⟨w.concat (P.port_edge s l true).symm,by rw [Walk.length_concat,hw]; rfl⟩

lemma link (l : Link A R) : (P.graph s).Reachable (P.atCore (P.port l false)) (P.atCore (P.port l true)) := by
  obtain ⟨w,_⟩ := P.walk_link s l; exact w.reachable

lemma pins (a : A) (b c : Bool) : (P.graph s).Reachable (P.atCore (.pin a b)) (P.atCore (.pin a c)) := by
  cases b <;> cases c
  · exact Reachable.refl _
  · exact P.link s (.inl a)
  · exact (P.link s (.inl a)).symm
  · exact Reachable.refl _

lemma pin_dist (a : A) (b c : Bool) : (P.graph s).dist (P.atCore (.pin a b)) (P.atCore (.pin a c)) ≤ 5 := by
  obtain ⟨w,hw⟩ := P.walk_link s (.inl a)
  have h : (P.graph s).dist (P.atCore (.pin a false)) (P.atCore (.pin a true)) ≤ 5 := by
    apply (dist_le w).trans; rw [hw,n,pad]; split <;> decide
  cases b <;> cases c
  · simp
  · exact h
  · rw [dist_comm]; exact h
  · simp

abbrev root (j : R) := P.atCore (tap j none)

lemma tap_reach (j : R) (c : Color) : (P.graph s).Reachable (P.root j) (P.atCore (tap j c)) := by
  cases c with
  | none => exact Reachable.refl _
  | some b => apply Adj.reachable; rw [root,core]; cases b <;> simp [Frame.base]

lemma gate_reach (j : R) (b : Bool) : (P.graph s).Reachable (P.root j) (P.atCore (gate j b)) :=
  (P.tap_reach s j (some b)).trans (Adj.reachable ((P.core s _ _).mpr (by simp [Frame.base])))

lemma pin_reach (a : A) (b : Bool) : (P.graph s).Reachable (P.root (P.face a).1) (P.atCore (pin a b)) := by
  apply (P.tap_reach s (P.face a).1 (P.face a).2).trans
  apply Reachable.trans _ (P.pins s a (!(s a)) b)
  apply Adj.reachable; rw [core]
  simpa [Frame.back] using P.back_mem s (P.face a).1 (P.face a).2

lemma root_reach (x : Core A R) : ∃ j, (P.graph s).Reachable (P.root j) (P.atCore x) := by
  cases x with
  | tap j c => exact ⟨j,P.tap_reach ..⟩
  | gate j b => exact ⟨j,P.gate_reach ..⟩
  | pin a b => exact ⟨_,P.pin_reach ..⟩
  | hub a =>
    refine ⟨_,(P.pin_reach s a true).trans (Adj.reachable ?_)⟩
    rw [core]; simp [Frame.base,Frame.center]

lemma accessible (x : P.V) : ∃ j, (P.graph s).Reachable (P.root j) x := by
  rcases x with x|⟨l,i⟩
  · exact P.root_reach s x
  · obtain ⟨w,_⟩ := P.walk_to s l i
    obtain ⟨j,hj⟩ := P.root_reach s (P.port l false)
    exact ⟨j,hj.trans w.reachable⟩

lemma guard_reach (j : R) : (P.graph s).Reachable (P.root j) (P.root (P.next j)) :=
  ((P.gate_reach s j true).trans (P.link s (.inr j))).trans (P.gate_reach s _ false).symm

lemma peer_reach (a : A) : (P.graph s).Reachable (P.root (P.face a).1) (P.root (P.face (P.peer a)).1) := by
  apply (P.pin_reach s a (s a)).trans
  apply Reachable.trans _ (P.pin_reach s (P.peer a) (s (P.peer a))).symm
  exact ((P.core s _ _).mpr (P.private_mem s a)).reachable

/-- For the two copies, each guard permutation has a single orbit within a
copy and just one unpaired side suffices to connect the two orbits. -/
def Linked : Prop := ∀ T : R → Prop, (∀ j, T j → T (P.next j)) →
  (∀ a, T (P.face a).1 → T (P.face (P.peer a)).1) → ∀ i j, T i → T j

theorem connected [Nonempty R] (h : P.Linked) : (P.graph s).Connected := by
  have : Nonempty P.V := ⟨P.root (Classical.arbitrary R)⟩
  constructor; intro x y
  obtain ⟨i,hi⟩ := P.accessible s x
  obtain ⟨j,hj⟩ := P.accessible s y
  exact (h (fun r => (P.graph s).Reachable x (P.root r))
    (fun r hr => hr.trans (P.guard_reach s r))
    (fun a ha => ha.trans (P.peer_reach s a)) i j hi.symm).trans hj

/-- A matching edge may move at either end, but only within one pin pair. -/
def Movable (x y : Core A R) := x = y ∨ ∃ a b c, x = pin a b ∧ y = pin a c

lemma move_dist {x y : Core A R} (h : Movable x y) : (P.graph s).dist (P.atCore x) (P.atCore y) ≤ 5 := by
  rcases h with rfl|⟨a,b,c,rfl,rfl⟩
  · simp
  · exact P.pin_dist ..

lemma replacement (s t : A → Bool) {x y : Core A R} (he : y ∈ P.base s x) :
    ∃ x' y', Movable x x' ∧ Movable y y' ∧ y' ∈ P.base t x' := by
  have keep (h : y ∈ P.base t x) : ∃ x' y', Movable x x' ∧ Movable y y' ∧ y' ∈ P.base t x' :=
    ⟨x,y,.inl rfl,.inl rfl,h⟩
  cases x with
  | hub a => exact keep he
  | gate j b => exact keep he
  | pin a b =>
    simp only [Frame.base,mem_insert,mem_singleton] at he
    rcases he with h|rfl
    · exact keep (mem_insert.mpr (.inl h))
    rcases Bool.eq_or_eq_not b (s a) with rfl|rfl
    · rw [Frame.external_on]
      exact ⟨_,_,.inr ⟨a,_,_,rfl,rfl⟩,.inr ⟨P.peer a,_,_,rfl,rfl⟩,P.private_mem t a⟩
    · rw [Frame.external_off]
      exact ⟨pin a (!(t a)),_,.inr ⟨a,_,_,rfl,rfl⟩,.inl rfl,by simp [Frame.base]⟩
  | tap j c =>
    by_cases h : y = P.back s j c
    · subst y; exact ⟨_,_,.inl rfl,.inr ⟨P.side j c,_,_,rfl,rfl⟩,P.back_mem t j c⟩
    · apply keep; cases c <;> simp [Frame.base,h] at he ⊢ <;> tauto

lemma one {V : Type} {G : SimpleGraph V} {x y : V} (h : G.Adj x y) : G.dist x y ≤ 1 :=
  dist_le h.toWalk

theorem reroute {s t : A → Bool} (hc : (P.graph t).Connected) {x y : P.V}
    (he : (P.graph s).Adj x y) : (P.graph t).dist x y ≤ 11 := by
  rcases x with x|⟨l,i⟩ <;> rcases y with y|⟨k,j⟩
  · obtain ⟨a,b,ha,hb,h⟩ := P.replacement s t ((P.core s _ _).mp he)
    apply (hc.dist_triangle (v := P.atCore a)).trans
    apply (Nat.add_le_add (P.move_dist t ha) (hc.dist_triangle (v := P.atCore b))).trans
    have hb' := P.move_dist t hb; rw [dist_comm] at hb'
    exact Nat.add_le_add_left (Nat.add_le_add (one ((P.core t _ _).mpr h)) hb') 5
  · exact (one (G := P.graph t) (P.symm t he.symm)).trans (by decide)
  · apply le_trans _ (by decide : 1 ≤ 11); apply one; exact he
  · apply le_trans _ (by decide : 1 ≤ 11); apply one; exact he
end LPPCP.Graphic.Network
