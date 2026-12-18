module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.NetScope
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

open Paired Venue

/-!
Show absence of bridges by examining arbitrary two-colorings.
If at most one edge has differently colored ends, then the
coloring is constant. This formulation also covers connectivity.
-/
variable {V : Type} {G : SimpleGraph V} {q : V → Bool}

def Thin (G : SimpleGraph V) (q : V → Bool) : Prop :=
  ∀ ⦃a b u v⦄, G.Adj a b → q a ≠ q b → G.Adj u v → q u ≠ q v → s(a,b) = s(u,v)

def Robust (G : SimpleGraph V) : Prop :=
  ∀ q : V → Bool, Thin G q → ∀ i j, q i = q j

lemma Thin.pair (h : Thin G q) {a b u v : V} (ha : G.Adj a b) (hu : G.Adj u v)
    (hn : s(a,b) ≠ s(u,v)) : q a = q b ∨ q u = q v := by
  by_contra! hh
  exact hn (h ha hh.1 hu hh.2)

lemma Thin.along {H : SimpleGraph V} {z : V} (e : Sym2 V)
    (hh : ∀ ⦃a b⦄, G.Adj a b → s(a,b) ≠ e → H.Adj a b)
    (hq : ∀ i, q i = true ↔ H.Reachable z i) : Thin G q := by
  have he {a b} (ha : G.Adj a b) (hn : q a ≠ q b) : s(a,b) = e := by
    by_contra hw
    have hu := (hh ha hw).reachable
    exact hn (Bool.eq_iff_iff.mpr (by rw [hq,hq]; exact ⟨(·.trans hu),(·.trans hu.symm)⟩))
  exact fun _ _ _ _ ha hb hu hv => (he ha hb).trans (he hu hv).symm

lemma Robust.delete (h : Robust G) (e : Sym2 V) : (G.deleteEdges {e}).Preconnected := by
  classical
  intro i j
  let q := fun v => decide ((G.deleteEdges {e}).Reachable i v)
  have he (v : V) : q v = true ↔ (G.deleteEdges {e}).Reachable i v := by simp [q]
  have ht := Thin.along (G := G) e (fun _ _ ha hn => SimpleGraph.deleteEdges_adj.mpr ⟨ha,hn⟩) he
  exact (he j).mp ((h _ ht j i).trans ((he i).mpr (.refl _)))

lemma Robust.connected [Nonempty V] (h : Robust G) : G.Connected := by
  constructor
  intro i j
  exact (h.delete s(i,j) i j).mono (G.deleteEdges_le _)

lemma Robust.no_bridge (h : Robust G) (e : Sym2 V) : ¬G.IsBridge e := by
  obtain ⟨i,j⟩ := e
  rw [SimpleGraph.isBridge_iff]
  exact not_not.mpr (h.delete _ i j)

lemma Thin.pull {I : Type} {H : SimpleGraph I} {f : I → V} (h : Thin G q)
    (hi : Function.Injective f) (he : ∀ ⦃i j⦄, H.Adj i j → G.Adj (f i) (f j)) :
    Thin H (q ∘ f) := by
  intro i j x y ha hb hc hd
  rw [Sym2.eq_iff]
  simpa only [Sym2.eq_iff,hi.eq_iff] using h (he ha) hb (he hc) hd

def pent : SimpleGraph (Fin 5) where
  Adj i j := polygon i j
  symm := ⟨fun _ _ h => (polygon_comm _ _).trans h⟩
  loopless := ⟨by change ∀ i, ¬polygon i i; decide⟩

lemma pent_robust : Robust pent := by
  intro q h
  have a : pent.Adj 0 1 := by exact (by decide : polygon 0 1 = true)
  have b : pent.Adj 1 2 := by exact (by decide : polygon 1 2 = true)
  have c : pent.Adj 2 3 := by exact (by decide : polygon 2 3 = true)
  have d : pent.Adj 3 4 := by exact (by decide : polygon 3 4 = true)
  have e : pent.Adj 4 0 := by exact (by decide : polygon 4 0 = true)
  have ha := h.pair a b (by simp)
  have hb := h.pair a c (by simp)
  have hc := h.pair a d (by simp)
  have hd := h.pair a e (by simp)
  have he := h.pair b c (by simp)
  have hf := h.pair b d (by simp)
  have hg := h.pair b e (by simp)
  have hh := h.pair c d (by simp)
  have hi := h.pair c e (by simp)
  have hj := h.pair d e (by simp)
  have hu : q 0 = q 1 ∧ q 1 = q 2 ∧ q 2 = q 3 ∧ q 3 = q 4 := by grind
  have hv (i : Fin 5) : q i = q 0 := by fin_cases i <;> simp [← hu.2.2.2,← hu.2.2.1,← hu.2.1,← hu.1]
  exact fun i j => (hv i).trans (hv j).symm

/-- Along a single orbit even one exceptional successor is harmless.
    Its value is forced by the unchanged total number of ones. -/
lemma Single.almost {I : Type} [Fintype I] {R : Equiv.Perm I} (h : Single R)
    (a : I → Bool)
    (hc : ∀ i j, a i ≠ a (R i) → a j ≠ a (R j) → i = j) (i j : I) :
    a i = a j := by
  classical
  have he (k : I) : a k = a (R k) := by
    by_contra hn
    have hh : (∑ x ∈ univ.erase k, (a (R x)).toNat) =
        ∑ x ∈ univ.erase k, (a x).toNat := by
      refine sum_congr rfl fun x hx => ?_
      have hx' : a x = a (R x) := by
        by_contra hx'
        exact (mem_erase.mp hx).1 (hc _ _ hx' hn)
      rw [← hx']
    have hs := Equiv.sum_comp R (fun i => (a i).toNat)
    rw [← sum_erase_add _ _ (mem_univ k),← sum_erase_add _ (fun x => (a x).toNat) (mem_univ k),hh] at hs
    cases ha : a k <;> cases hb : a (R k) <;> simp [ha,hb] at hs hn
  let S := univ.filter (fun x => a i = a x)
  have ht : Stable R S := by intro x; simp [S,← he x]
  have hu : j ∈ S := by rw [h S ⟨i,by simp [S]⟩ ht]; simp
  exact (mem_filter.mp hu).2

end FixedHost.Rank.Graphic
