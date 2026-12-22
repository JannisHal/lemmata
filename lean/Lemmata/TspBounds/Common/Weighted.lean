module

public import Lemmata.TspBounds.Common.Paths

@[expose] public section

namespace Lemmata.TspBounds

/-! Integer-weighted roads. The infimum is attained, so expanding a
tour preserves its actual cost for the full shortest-path metric. -/
noncomputable section
namespace TspCount.Road
open Finset
variable {V E : Type} {G : Road V E} {w : E → ℕ} {x y : V} {d : ℝ}

def links (G : Road V E) (w : E → ℕ) : Links V :=
  fun x y d => ∃ e, G.Touches e x y ∧ d = w e

def distance (G : Road V E) (w : E → ℕ) := shortest (G.links w)

lemma routes [Nonempty V] (h : G.Linked (fun _ => 1)) (hw : ∀ e, 0 < w e) :
    Routes (G.links w) where
  connected := path_of_graph h.connected (by
    rintro a b ⟨_,e,he⟩
    exact ⟨_,e,he,rfl⟩)
  symm := by rintro x y _ ⟨e,he,rfl⟩; exact ⟨e,he.symm,rfl⟩
  unit := by
    rintro x y _ ⟨e,he,rfl⟩
    exact_mod_cast (show 1 ≤ w e from hw e)

lemma direct (h : Routes (G.links w)) (e : E) :
    G.distance w (G.src e) (G.dst e) ≤ w e :=
  h.upper (.edge ⟨e,.inl ⟨rfl,rfl⟩,rfl⟩)

lemma integral (p : Path (G.links w) x y d) : ∃ n : ℕ, d = n := by
  induction p with
  | nil => exact ⟨0,by simp⟩
  | edge h => obtain ⟨e,_,h⟩ := h; exact ⟨_,h⟩
  | append _ _ ih jh =>
    obtain ⟨n,rfl⟩ := ih
    obtain ⟨m,rfl⟩ := jh
    exact ⟨n+m,(Nat.cast_add _ _).symm⟩

lemma attained (h : Routes (G.links w)) (x y : V) :
    Path (G.links w) x y (G.distance w x y) := by
  classical
  have he : ∃ n : ℕ, Path (G.links w) x y (n:ℝ) := by
    obtain ⟨d,hd⟩ := h.connected x y
    obtain ⟨n,rfl⟩ := integral hd
    exact ⟨n,hd⟩
  have hm := Nat.find_spec he
  have hh : G.distance w x y = Nat.find he := by
    apply le_antisymm (h.upper hm)
    refine h.lower fun d hd => ?_
    obtain ⟨n,rfl⟩ := integral hd
    exact_mod_cast Nat.find_min' he hd
  rw [hh]
  exact hm

variable [Fintype E] [DecidableEq V] [DecidableEq E]

lemma path_leg (p : Path (G.links w) x y d) :
    ∃ m, G.Leg x y m ∧ (prices m w : ℝ) = d := by
  induction p with
  | nil => exact ⟨0,.nil _ _,by simp [prices]⟩
  | edge h =>
    obtain ⟨e,he,rfl⟩ := h
    exact ⟨_,.of_touches e he,by simp [prices,Pi.single_apply,ite_mul]⟩
  | append _ _ ih jh =>
    obtain ⟨m,hm,rfl⟩ := ih
    obtain ⟨n,hn,rfl⟩ := jh
    exact ⟨_,hm.append hn,by rw [prices_add,Nat.cast_add]⟩

lemma expand_weighted [Fintype V] (h : Routes (G.links w)) (C : Tour V) :
    ∃ m, G.Spanning m ∧ (prices m w : ℝ) = C.cost (G.distance w) := by
  choose l hl hp using fun x => path_leg (attained h x (C.visit x))
  refine ⟨_,of_legs C l hl,?_⟩
  have he : prices (fun e => ∑ x, l x e) w = ∑ x, prices (l x) w := by
    simp only [prices,sum_mul]
    rw [sum_comm]
  rw [he,Nat.cast_sum]
  exact sum_congr rfl fun x _ => hp x

end TspCount.Road
