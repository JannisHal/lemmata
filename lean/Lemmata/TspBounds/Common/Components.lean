module

public import Lemmata.TspBounds.Common.Road
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace Lemmata.TspBounds

/-! Components via invariant cuts. A connected collection of edges
on a set of colours spends at least one edge per colour after the first. -/
noncomputable section
namespace TspCount.Road
open Finset
variable {V E F : Type} [Fintype V] {G : Road V E} {m : E → ℕ}

open scoped Classical in
def part (G : Road V E) (m : E → ℕ) (x : V) :=
  univ.filter fun y => ∀ f, G.Stable m f → (f x ↔ f y)

lemma part_eq {x y : V} :
    G.part m x = G.part m y ↔ ∀ f, G.Stable m f → (f x ↔ f y) := by
  classical
  constructor
  · intro he
    have hc : y ∈ G.part m x := by rw [he]; simp [part]
    exact (mem_filter.mp hc).2
  · intro h
    ext z
    simp only [part,mem_filter,mem_univ,true_and]
    exact ⟨fun a f hf => (h f hf).symm.trans (a f hf),
      fun a f hf => (h f hf).trans (a f hf)⟩

lemma part_edge (e : E) (he : 0 < m e) : G.part m (G.src e) = G.part m (G.dst e) :=
  part_eq.mpr fun _ h => h e he

lemma part_stable (B : Finset V) : G.Stable m (fun x => G.part m x = B) :=
  fun e he => by simp only [part_edge (G := G) e he]

variable [Fintype E]

lemma colour_bound [Nonempty V] [DecidableEq F] (c : V → F) (q : E → ℕ)
    (connected : ∀ f : F → Prop, G.Stable q (f ∘ c) → ∀ x y, f (c x) ↔ f (c y)) :
    #(univ.image c) ≤ (∑ e, q e) + 1 := by
  classical
  let R := univ.image c
  let inside (S : Finset F) := univ.filter fun e => 0 < q e ∧ c (G.src e) ∈ S ∧ c (G.dst e) ∈ S
  let ok := R.powerset.filter fun S => S.card ≤ (inside S).card + 1
  let v : V := Classical.arbitrary V
  have hn : ok.Nonempty := by
    refine ⟨{c v},mem_filter.mpr ⟨mem_powerset.mpr ?_,by simp⟩⟩
    exact singleton_subset_iff.mpr (mem_image_of_mem c (mem_univ v))
  obtain ⟨S,hS,hmax⟩ := exists_max_image ok card hn
  obtain ⟨hSR,hc⟩ := mem_filter.mp hS
  have hv : S.Nonempty := by
    obtain ⟨x,hx⟩ := (show ∃ x ∈ ok, x.Nonempty from
      ⟨{c v},mem_filter.mpr ⟨mem_powerset.mpr (singleton_subset_iff.mpr
      (mem_image_of_mem c (mem_univ v))),by simp⟩,by simp⟩)
    exact card_pos.mp ((card_pos.mpr hx.2).trans_le (hmax x hx.1))
  have step (e : E) (he : 0 < q e) (x y : V) (ht : G.Touches e x y)
      (hx : c x ∈ S) : c y ∈ S := by
    by_contra hy
    let T := insert (c y) S
    have hsub : insert e (inside S) ⊆ inside T := by
      apply insert_subset
      · rcases ht with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [inside,T,he,ha,hb,hx]
      · intro a ha
        obtain ⟨hu,hp,hs,hd⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨hu,hp,mem_insert_of_mem hs,mem_insert_of_mem hd⟩
    have hn' : e ∉ inside S := by
      rcases ht with ⟨ha,hb⟩|⟨ha,hb⟩ <;> simp [inside,ha,hb,hy]
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hn'] at hle
    have heq : T.card = S.card+1 := card_insert_of_notMem hy
    have hok : T ∈ ok := mem_filter.mpr ⟨mem_powerset.mpr
      (insert_subset (mem_image_of_mem c (mem_univ y)) (mem_powerset.mp hSR)),by omega⟩
    have := hmax T hok
    omega
  have hs : G.Stable q ((· ∈ S) ∘ c) := fun e he =>
    ⟨step e he _ _ (.inl ⟨rfl,rfl⟩),step e he _ _ (.inr ⟨rfl,rfl⟩)⟩
  obtain ⟨a,ha⟩ := hv
  obtain ⟨x,_,rfl⟩ := mem_image.mp (mem_powerset.mp hSR ha)
  have hrs : R ⊆ S := by
    intro b hb
    obtain ⟨y,_,rfl⟩ := mem_image.mp hb
    exact (connected _ hs x y).mp ha
  have hq : (inside S).card ≤ ∑ e, q e := calc
    _ = ∑ _ ∈ inside S, (1:ℕ) := by simp
    _ ≤ ∑ e ∈ inside S, q e := sum_le_sum fun _ he => (mem_filter.mp he).2.1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros; omega)
  exact (card_le_card hrs).trans (hc.trans (Nat.add_le_add_right hq _))

end TspCount.Road
