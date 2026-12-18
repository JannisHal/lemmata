module

public import Lemmata.BoundedIndependence.FixedHost.Paired.Cubic
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.Paired
open Finset
open scoped BigOperators symmDiff
open Real (exp)

/-! Each switch flip toggles precisely its two row flags. -/
variable {J E X : Type} [DecidableEq E] [Fintype E] [DecidableEq J] [Fintype J]

omit [Fintype E] in
lemma parity_flip (S : Finset E) (i : E) (w : Cube E) :
    parity S (Fourth.flip i w) = if i ∈ S then !(parity S w) else parity S w := by
  have he := Fourth.chi_flip i S w
  rw [← sign_parity, ← sign_parity] at he
  cases h1 : parity S (Fourth.flip i w) <;> cases h2 : parity S w <;>
    by_cases h : i ∈ S <;> simp [h1,h2,h,sign] at he ⊢ <;> linarith

namespace Cubic
variable (G : Cubic J E X)

def flags (b : Cube J) (w : Cube E) := univ.filter (fun j => b j ≠ parity (G.row j) w)

omit [Fintype E] [DecidableEq J] in
@[simp] lemma mem_flags (b : Cube J) (w : Cube E) (j : J) :
    j ∈ G.flags b w ↔ b j ≠ parity (G.row j) w := by simp [flags]

omit [Fintype E] [DecidableEq J] in
lemma same_target {b c : Cube J} {w : Cube E} (h : G.flags b w = G.flags c w) :
    b = c := by
  funext j
  have he : j ∈ G.flags b w ↔ j ∈ G.flags c w := by rw [h]
  rw [mem_flags,mem_flags] at he
  cases hb : b j <;> cases hc : c j <;> cases hw : parity (G.row j) w <;>
    simp_all

omit [Fintype E] [DecidableEq J] in
lemma flipped (b : Cube J) (w : Cube E) (i : E) (j : J) :
    j ∈ G.flags b (Fourth.flip i w) ↔
      if i ∈ G.row j then j ∉ G.flags b w else j ∈ G.flags b w := by
  rw [mem_flags,mem_flags,parity_flip]
  by_cases h : i ∈ G.row j <;> cases hb : b j <;> cases hw : parity (G.row j) w <;>
    simp [h]

omit [Fintype E] in
lemma remove_pair {b : Cube J} {w : Cube E} {i : E}
    (hl : G.lo i ∈ G.flags b w) (hr : G.hi i ∈ G.flags b w) :
    (G.flags b (Fourth.flip i w)).card + 2 ≤ (G.flags b w).card := by
  have hs : G.flags b (Fourth.flip i w) ⊆ ((G.flags b w).erase (G.lo i)).erase (G.hi i) := by
    intro j hj
    simp only [flipped,G.incidence] at hj
    by_cases h1 : j = G.lo i
    · rw [ite_eq_left (Or.inl h1)] at hj
      exact (hj (h1.symm ▸ hl)).elim
    by_cases h2 : j = G.hi i
    · rw [ite_eq_left (Or.inr h2)] at hj
      exact (hj (h2.symm ▸ hr)).elim
    rw [ite_eq_right (not_or.mpr ⟨h1,h2⟩)] at hj
    exact mem_erase.mpr ⟨h2,mem_erase.mpr ⟨h1,hj⟩⟩
  have he := card_erase_add_one hl
  have he' := card_erase_add_one (mem_erase.mpr ⟨(G.different i).symm,hr⟩)
  have := card_le_card hs
  omega

omit [Fintype E] in
lemma move {b : Cube J} {w : Cube E} {i : E}
    (h : i ∈ G.touched (G.flags b w)) :
    (G.flags b (Fourth.flip i w)).card ≤ (G.flags b w).card := by
  have hs (a c : J) (ha : a ∈ G.flags b w)
      (he : ∀ j, i ∈ G.row j ↔ j = a ∨ j = c) :
      G.flags b (Fourth.flip i w) ⊆ insert c ((G.flags b w).erase a) := by
    intro j hj
    simp only [flipped,he] at hj
    by_cases h1 : j = a
    · rw [ite_eq_left (Or.inl h1)] at hj
      exact (hj (h1.symm ▸ ha)).elim
    by_cases h2 : j = c
    · exact mem_insert.mpr (.inl h2)
    rw [ite_eq_right (not_or.mpr ⟨h1,h2⟩)] at hj
    exact mem_insert.mpr (.inr (mem_erase.mpr ⟨h1,hj⟩))
  rcases (G.touched_iff i _).mp h with h|h
  · exact (card_le_card (hs _ (G.hi i) h (G.incidence i))).trans
      ((card_insert_le _ _).trans (card_erase_add_one h).le)
  · exact (card_le_card (hs _ (G.lo i) h (fun j => (G.incidence i j).trans or_comm))).trans
      ((card_insert_le _ _).trans (card_erase_add_one h).le)

end Cubic

end FixedHost.Rank.Paired
