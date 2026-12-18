module

public import Lemmata.BoundedIndependence.FixedHost.Graphic.Swap
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Graphic
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-!
On a subcubic graph a 2-factor leaves at most one unused edge at
each vertex. Every edge between different current cycles can be used
to merge them. Both new arcs then have graph distance at most two.
-/
variable {V : Type} {p : Equiv.Perm V} {G : SimpleGraph V} {T : Finset V} {u v : V}

def Ready (G : SimpleGraph V) (p : Equiv.Perm V) : Prop :=
  ∀ S : Finset V, Stable p S → ∀ x ∈ S, ∀ y ∉ S, G.Adj x y →
    G.Adj x (p x) ∧ ∀ z ∉ S, G.Adj x z → z = y

def AtMostThree (G : SimpleGraph V) : Prop :=
  ∀ x : V, ∃ U : Finset V, U.card ≤ 3 ∧ ∀ y, G.Adj x y → y ∈ U

lemma initial (hg : AtMostThree G) (hp : ∀ i, G.Adj i (p i))
    (hne : ∀ i, p i ≠ p.symm i) : Ready G p := by
  classical
  intro S hs x hx y hy ha
  refine ⟨hp x,?_⟩
  intro z hz hb
  by_contra hn
  have hj := (hs x).mpr hx
  have hk := (hs.symm x).mpr hx
  obtain ⟨U,hu,h⟩ := hg x
  have hh : ({z,y,p x,p.symm x} : Finset V) ⊆ U := by
    have h' : G.Adj x (p.symm x) := by simpa using (hp (p.symm x)).symm
    simp [insert_subset_iff,h _ ha,h _ hb,h _ (hp x),h _ h']
  have hc : ({z,y,p x,p.symm x} : Finset V).card = 4 := by
    simp [card_insert_of_notMem,hn,hne x,
      (ne_of_mem_of_not_mem hj hy).symm,(ne_of_mem_of_not_mem hk hy).symm,
      (ne_of_mem_of_not_mem hj hz).symm,(ne_of_mem_of_not_mem hk hz).symm]
  have := card_le_card hh
  omega

variable [DecidableEq V]

lemma Ready.swap (hr : Ready G p) (ht : Stable p T) (hu : u ∈ T) (hv : v ∉ T)
    (had : G.Adj u v) : Ready G (merge p u v) := by
  intro S hs x hx y hy hxy
  obtain ⟨hs',he⟩ := merge_stable ht hu hv hs
  obtain ⟨ha,hb⟩ := hr S hs' x hx y hy hxy
  refine ⟨?_,hb⟩
  have h1 : x ≠ u := by
    rintro rfl
    have hh := hr _ (hs'.inter ht) x (mem_inter.mpr ⟨hx,hu⟩) v
      (fun hm => hv (mem_inter.mp hm).2) had
    have heq := hh.2 y (fun hm => hy (mem_inter.mp hm).1) hxy
    exact hy (heq.symm ▸ he.mp hx)
  have h2 : x ≠ v := by
    rintro rfl
    have hh := hr _ (hs'.diff ht) x (mem_sdiff.mpr ⟨hx,hv⟩) u
      (fun hm => (mem_sdiff.mp hm).2 hu) had.symm
    have heq := hh.2 y (fun hm => hy (mem_sdiff.mp hm).1) hxy
    exact hy (heq.symm ▸ he.mpr hx)
  rwa [merge_else h1 h2]

variable [Fintype V]

lemma Ready.two (hr : Ready G p) (ht : Stable p T) (hu : u ∈ T) (hv : v ∉ T)
    (had : G.Adj u v) (hc : G.Connected) (hh : ∀ x, G.dist x (p x) ≤ 2) :
    ∀ x, G.dist x (merge p u v x) ≤ 2 := by
  have ha := (hr T ht u hu v hv had).1
  have hb := (hr Tᶜ (fun x => by simp [ht x]) v (mem_compl.mpr hv)
    u (by simp [hu]) had.symm).1
  intro x
  by_cases hx : x = u
  · subst x
    rw [merge_left]
    exact hc.dist_triangle (v := v) |>.trans
      (by rw [SimpleGraph.dist_eq_one_iff_adj.mpr had,SimpleGraph.dist_eq_one_iff_adj.mpr hb])
  by_cases hy : x = v
  · subst x
    rw [merge_right]
    exact hc.dist_triangle (v := u) |>.trans
      (by rw [SimpleGraph.dist_eq_one_iff_adj.mpr had.symm,SimpleGraph.dist_eq_one_iff_adj.mpr ha])
  rw [merge_else hx hy]
  exact hh x

end FixedHost.Rank.Graphic
