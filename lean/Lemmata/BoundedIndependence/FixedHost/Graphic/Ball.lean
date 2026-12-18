module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Selected
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
Read all candidate edges that a walk of at most n steps from u
could visit. The resulting bit set is independent of the target
word. It need not describe the rest of the graph.
-/
open Local
variable {I V : Type} [DecidableEq I] {d k n : ℕ}

structure Scope (G : Cube I → SimpleGraph V) (d k : ℕ) where
  near : V → Finset V
  bits : V → V → Finset I
  degree : ∀ i, (near i).card ≤ d
  width : ∀ i j, (bits i j).card ≤ k
  covers : ∀ {x i j}, (G x).Adj i j → j ∈ near i
  reads : ∀ i j, Reads (bits i j) (fun x => (G x).Adj i j)

def budget (d k : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => d*(k+budget d k n)

namespace Scope
variable {G : Cube I → SimpleGraph V} (P : Scope G d k)

def look (i : V) : ℕ → Finset I
  | 0 => ∅
  | n+1 => (P.near i).biUnion fun j => P.bits i j ∪ look j n

lemma size (i : V) (n : ℕ) : (P.look i n).card ≤ budget d k n := by
  induction n generalizing i with
  | zero => simp [look,budget]
  | succ n ih =>
    rw [look,budget]
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _ ∈ P.near i, (k + budget d k n) :=
        sum_le_sum fun j _ => (card_union_le _ _).trans (Nat.add_le_add (P.width _ _) (ih j))
      _ ≤ _ := by
        rw [sum_const,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (P.degree i)

lemma copy_walk {x y : Cube I} {i j : V} (p : (G x).Walk i j)
    (hp : p.length ≤ n) (he : ∀ a ∈ P.look i n, x a = y a) :
    ∃ q : (G y).Walk i j, q.length = p.length := by
  induction p generalizing n with
  | nil => exact ⟨.nil,rfl⟩
  | @cons i b j h p ih =>
    cases n with
    | zero => simp at hp
    | succ n =>
      have hs : P.bits i b ∪ P.look b n ⊆ P.look i (n+1) :=
        fun _ ha => mem_biUnion.mpr ⟨b,P.covers h,ha⟩
      have hh : (G x).Adj i b = (G y).Adj i b :=
        P.reads i b x y (fun a ha => he a (hs (mem_union_left _ ha)))
      obtain ⟨q,hq⟩ := ih (n := n) (by simpa using hp)
        (fun a ha => he a (hs (mem_union_right _ ha)))
      exact ⟨.cons (hh ▸ h) q,by simp [hq]⟩

lemma le {x y : Cube I} {i j : V} (hc : (G x).Connected) (hh : (G x).dist i j ≤ n)
    (he : ∀ a ∈ P.look i n, x a = y a) : (G y).dist i j ≤ (G x).dist i j := by
  obtain ⟨p,hp⟩ := (hc i j).exists_walk_length_eq_dist
  obtain ⟨q,hq⟩ := P.copy_walk p (hp.le.trans hh) he
  exact (SimpleGraph.dist_le q).trans (hq.trans hp).le

lemma distance {i j : V} (hc : ∀ x, (G x).Connected) (hh : ∀ x, (G x).dist i j ≤ n) :
    Reads (P.look i n) (fun x => (G x).dist i j) := by
  intro x y he
  exact le_antisymm (P.le (hc y) (hh y) (fun a ha => (he a ha).symm))
    (P.le (hc x) (hh x) he)

end Scope

end FixedHost.Rank.Graphic
