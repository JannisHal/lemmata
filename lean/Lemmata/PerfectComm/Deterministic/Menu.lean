module

public import Lemmata.PerfectComm.Deterministic.Bins
public import Lemmata.PerfectComm.Deterministic.Domination

@[expose] public section

/-! A public table with a checked covering guarantee. Unlike an
existential cover statement this retains the contents of every entry. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated

variable {α β : Type} {G : SimpleGraph α} {U X Y S T : Finset α}
  {m n k l : ℕ} {P Q R : Finset α → Prop} {A B : Finset (Finset α)}

structure Menu (G : SimpleGraph α) (P : Finset α → Prop) (V : Finset α) (n : ℕ)
    (L : Finset (Finset α)) : Prop where
  size : L.card ≤ n
  good : ∀ U ∈ L, P U
  hit : ∀ K : Finset α, G.IsClique (K : Set α) → ∃ U ∈ L, K ∩ V ⊆ U

namespace Menu

theorem fixed (hs : P S) (vs : U ⊆ S) : Menu G P U 1 {S} :=
  ⟨by simp,by simpa using hs,fun K _ => ⟨S,mem_singleton_self _,inter_subset_right.trans vs⟩⟩

theorem mono (h : Menu G P U n A) (sub : X ⊆ U) (cap : n ≤ m)
    (next : ∀ U, P U → Q U) : Menu G Q X m A := by
  refine ⟨h.size.trans cap,fun U hu => next U (h.good U hu),?_⟩
  intro K hk
  obtain ⟨V,hv,sub'⟩ := h.hit K hk
  exact ⟨V,hv,(inter_subset_inter le_rfl sub).trans sub'⟩

theorem restrict (h : Menu G P U n A) (sub : X ⊆ U) (cap : n ≤ m) :
    Menu G P X m A := h.mono sub cap (fun _ => id)

def cross (A B : Finset (Finset α)) :=
  (A ×ˢ B).image fun t => t.1 ∪ t.2

theorem join (a : Menu G P X m A) (b : Menu G Q Y n B)
    (mix : ∀ S T, P S → Q T → R (S ∪ T)) : Menu G R (X ∪ Y) (m*n) (cross A B) := by
  refine ⟨?_,?_,?_⟩
  · exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul a.size b.size)
  · intro Z hz
    obtain ⟨⟨S,T⟩,h,rfl⟩ := mem_image.mp hz
    exact mix S T (a.good S (mem_product.mp h).1) (b.good T (mem_product.mp h).2)
  · intro K hk
    obtain ⟨S,sl,xs⟩ := a.hit K hk
    obtain ⟨T,tm,yt⟩ := b.hit K hk
    refine ⟨S ∪ T,mem_image.mpr ⟨(S,T),mem_product.mpr ⟨sl,tm⟩,rfl⟩,?_⟩
    rw [inter_union_distrib_left]
    exact union_subset_union xs yt

theorem select (L : Finset β) (F : β → Finset α) (E : β → Finset (Finset α))
    (cost : L.card ≤ m) (sub : ∀ i ∈ L, Menu G P (F i) n (E i))
    (which : ∀ K : Finset α, G.IsClique (K : Set α) → ∃ i ∈ L, K ∩ U ⊆ F i) :
    Menu G P U (m*n) (L.biUnion E) := by
  refine ⟨(card_flat (fun i hi => (sub i hi).size)).trans (Nat.mul_le_mul_right n cost),?_,?_⟩
  · intro X h
    obtain ⟨i,il,xi⟩ := mem_biUnion.mp h
    exact (sub i il).good X xi
  · intro K hk
    obtain ⟨i,il,cap⟩ := which K hk
    obtain ⟨X,xi,hx⟩ := (sub i il).hit K hk
    exact ⟨X,mem_biUnion.mpr ⟨i,il,xi⟩,(subset_inter inter_subset_left cap).trans hx⟩

theorem merge (a : Menu G (Pack P k) X m A) (b : Menu G (Pack P l) Y n B) :
    Menu G (Pack P (k+l)) (X ∪ Y) (m*n) (cross A B) := a.join b (fun _ _ => Pack.add)

theorem widen (a : Menu G (Pack P k) X m A) (kl : k ≤ l) (mn : m ≤ n) :
    Menu G (Pack P l) X n A := by
  apply a.mono le_rfl mn
  rintro S ⟨L,sl,h⟩
  exact ⟨L,sl.trans kl,h⟩

end Menu
end Lemmata.PerfectComm.StabGen
