module

public import Lemmata.BoundedIndependence.Stable.Expansion
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
/-! Transposed Tanner checks. A short global dependence would give a short
nonempty local dependence on the larger of its two vertex supports. -/
noncomputable section
open Finset FixedHost.Rank OAI.UniqueGamesTheorem.Foundations.PCP PoweringWalks SpectralReturn
open scoped Classical
namespace Stable.Tanner
variable {X P Y : Type} [DecidableEq X] [DecidableEq P] [DecidableEq Y]
  (G : PortGraph X P) (A : P → Finset Y)

def atEnd (i : X × P) : Finset (X × Y) := (A i.2).image (Prod.mk i.1)

def checks (i : X × P) := (atEnd A i).disjSum (atEnd A (G.rot i))

omit [DecidableEq P] in
lemma mem_atEnd (i : X × P) (x : X) (y : Y) :
    (x,y) ∈ atEnd A i ↔ i.1 = x ∧ y ∈ A i.2 := by simp [atEnd,and_comm]

omit [DecidableEq P] in
lemma width (h : ∀ p, (A p).card = 3) (i : X × P) : (checks G A i).card ≤ 6 := by
  have hw (j : X × P) : (atEnd A j).card ≤ 3 := card_image_le.trans (h j.2).le
  rw [checks,card_disjSum]; exact Nat.add_le_add (hw _) (hw _)

lemma flip_count (T : Finset (X × P)) (x : X) (y : Y) :
    (T.filter fun i => Sum.inr (x,y) ∈ checks G A i).card =
      ((T.image G.rot).filter fun i => (x,y) ∈ atEnd A i).card := by
  have he : (T.filter fun i => Sum.inr (x,y) ∈ checks G A i).image G.rot =
      (T.image G.rot).filter fun i => (x,y) ∈ atEnd A i := by
    ext i
    rw [mem_filter,mem_image,mem_image]
    constructor
    · rintro ⟨j,hj,rfl⟩
      exact ⟨⟨j,(mem_filter.mp hj).1,rfl⟩,inr_mem_disjSum.mp (mem_filter.mp hj).2⟩
    · rintro ⟨⟨j,hj,rfl⟩,hi⟩
      exact ⟨j,mem_filter.mpr ⟨hj,inr_mem_disjSum.mpr hi⟩,rfl⟩
  rw [← he,card_image_of_injective _ G.rot.injective]

variable [Fintype X] [Fintype P]

def fiber (T : Finset (X × P)) (x : X) := univ.filter fun p => (x,p) ∈ T

omit [Fintype X] in
lemma count (T : Finset (X × P)) (x : X) (y : Y) :
    (T.filter fun i => (x,y) ∈ atEnd A i).card =
      ((fiber T x).filter fun p => y ∈ A p).card := by
  have he : T.filter (fun i => (x,y) ∈ atEnd A i) =
      ((fiber T x).filter fun p => y ∈ A p).image (Prod.mk x) := by
    ext ⟨a,p⟩
    by_cases h : a = x
    · subst a; simp [mem_atEnd,fiber]
    · simp [mem_atEnd,fiber,h,Ne.symm h]
  rw [he,card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2)]

lemma usage {L : ℕ} (h : ∀ y, (univ.filter fun p => y ∈ A p).card ≤ L)
    (v : (X × Y) ⊕ (X × Y)) : (univ.filter fun i => v ∈ checks G A i).card ≤ L := by
  have hc (T : Finset (X × P)) (x : X) (y : Y) :
      (T.filter fun i => (x,y) ∈ atEnd A i).card ≤ L := by
    rw [count]
    exact (card_le_card (filter_subset_filter _ (subset_univ _))).trans (h y)
  rcases v with ⟨x,y⟩|⟨x,y⟩
  · simp only [checks,inl_mem_disjSum]; exact hc _ _ _
  · rw [flip_count]; exact hc _ _ _

variable [Nonempty X] [Nonempty P] {ε l : ℝ} {r d : ℕ}

lemma light (hc : SpectralCertificate G l) (hε : 0 < ε) (hl : l < ε)
    (hr : 2*ε*Fintype.card P ≤ r) (T : Finset (X × P)) (hn : T.Nonempty)
    (ht : (T.card : ℝ) ≤ ε * Fintype.card X)
    (hs : ((T.image G.rot).image Prod.fst).card ≤ (T.image Prod.fst).card) :
    ∃ x, (fiber T x).Nonempty ∧ (fiber T x).card ≤ r := by
  have ht' : ((((T.image G.rot).image Prod.fst).card):ℝ) ≤ ε * Fintype.card X :=
    (Nat.cast_le.mpr (hs.trans card_image_le)).trans ht
  obtain ⟨x,hx,hb⟩ := small hε hl G hc _ _ (hn.image _) hs ht'
  obtain ⟨⟨a,p⟩,ha,rfl⟩ := mem_image.mp hx
  refine ⟨a,⟨p,mem_filter.mpr ⟨mem_univ _,ha⟩⟩,?_⟩
  apply Nat.le_of_lt
  apply lt_of_le_of_lt (card_le_card ?_) (Nat.cast_lt.mp (hb.trans_le hr))
  exact fun q hq => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ (mem_image_of_mem _ (mem_filter.mp hq).2)⟩

lemma independent (hc : SpectralCertificate G l) (hε : 0 < ε) (hl : l < ε)
    (hr : 2*ε*Fintype.card P ≤ r) (ha : IndependentTo A r)
    (hd : (2:ℝ)*d ≤ ε*Fintype.card X) : IndependentTo (checks G A) (2*d) := by
  intro T hn hT
  have ht : (T.card:ℝ) ≤ ε*Fintype.card X := le_trans (by exact_mod_cast hT) hd
  have hp := nonempty_iff_ne_empty.mpr hn
  rcases le_total ((T.image G.rot).image Prod.fst).card (T.image Prod.fst).card with hs|hs
  · obtain ⟨x,hx,hb⟩ := light G hc hε hl hr T hp ht hs
    obtain ⟨y,hy⟩ := ha _ hx.ne_empty hb
    refine ⟨.inl (x,y),?_⟩
    simp only [checks,inl_mem_disjSum,count]; exact hy
  · have he : (T.image G.rot).image G.rot = T := by
      rw [image_image,show G.rot ∘ G.rot = id from funext G.rot_involutive,image_id]
    obtain ⟨x,hx,hb⟩ := light G hc hε hl hr (T.image G.rot) (hp.image _)
      ((Nat.cast_le.mpr card_image_le).trans ht) (by rw [he]; exact hs)
    obtain ⟨y,hy⟩ := ha _ hx.ne_empty hb
    refine ⟨.inr (x,y),?_⟩
    rw [flip_count,count]; exact hy
end Stable.Tanner
