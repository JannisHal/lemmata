module

public import Lemmata.TspBounds.Weighted.Prune
public import Lemmata.TspBounds.Common.Expand

@[expose] public section

namespace Lemmata.TspBounds

/-! The two ends of an exterior edge share its cost. If a hub is
undercharged, pruning frees the other end's share as well. -/
noncomputable section
namespace TspWeighted
open Finset TspCount TspCount.Road
variable {J E : Type} [DecidableEq J] [Fintype E] [Fintype J]
variable {G : Road (Point J) E} {hub : J → Bool} {a : J → Six} {m : E → ℕ} {L : Finset J}

def fare : Point J ⊕ E → ℕ := Sum.elim (fun p => length6 p.2) (fun _ => 30)

omit [DecidableEq J] in
lemma prices_counts (a : J → Six) (m : E → ℕ) :
    prices (counts a m) fare = (∑ i, inside (a i)) + 30 * ∑ e, m e := by
  rw [prices,Fintype.sum_sum_type,Fintype.sum_prod_type,mul_sum]
  exact congrArg₂ (· + ·) rfl (sum_congr rfl fun e _ => mul_comm (m e) 30)

lemma cost_bound (L : Finset J) (a : J → Six) (m : E → ℕ) (G : Road (Point J) E) :
    (∑ i ∈ L, cost6 (a i) (exterior G m i)) ≤
      (∑ i ∈ L, inside (a i)) + 30 * ∑ e, m e := by
  have he : (∑ i, outside (exterior G m i)) = 2 * ∑ e, m e := by
    rw [← sum_deg G,Fintype.sum_prod_type]; rfl
  simp only [cost6,sum_add_distrib,← mul_sum]
  rw [show 30 = 15*2 by decide,mul_assoc,← he]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _
    (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _))) _

theorem Live.charge (h : Live G hub L a m) (p : Ports G hub) (t : J → Bool) :
    (∑ i ∈ L, bill (hub i) (t i) (exterior G m i)) ≤
      (∑ i ∈ L, inside (a i)) + 30 * ∑ e, m e := by
  classical
  induction L using Finset.strongInductionOn generalizing m with
  | _ L ih =>
    by_cases ok : ∀ i ∈ L, bill (hub i) (t i) (exterior G m i) ≤ cost6 (a i) (exterior G m i)
    · exact (sum_le_sum ok).trans (cost_bound _ _ _ _)
    push Not at ok
    obtain ⟨i,hi,hb⟩ := ok
    obtain ⟨hh,hc,h₈,he,ht⟩ :=
      (assessed (grades (h.localOK p i hi)) (hub i) (t i)).resolve_left hb.not_ge
    obtain ⟨e,hm,hd,hs⟩ := doubled p hh he ht
    have hu := ih (L.erase i) (erase_ssubset hi) (h.prune p hh hm hd hs)
    have hv (j) : bill (hub j) (t j) (exterior G (discard m e) j) =
        bill (hub j) (t j) (exterior G m j) := by
      rw [bill,bill,discard_view G hd]
    simp only [hv] at hu
    rw [← sum_erase_add _ _ hi,← sum_erase_add _ (fun j => inside (a j)) hi,discard_sum hd]
    rw [cost6,ht] at h₈
    omega

theorem spanning_charge (p : Ports G hub) (t : J → Bool)
    (h : (circuit G).Spanning (counts a m)) :
    (∀ i, valid (view (t i) (exterior G m i))) ∧
    (∑ i, bill (hub i) (t i) (exterior G m i)) ≤ prices (counts a m) fare := by
  have hl : Live G hub univ a m :=
    ⟨fun _ _ => mem_univ _, h.even,fun f hf x y _ _ => h.linked f hf x y⟩
  rw [prices_counts]
  exact ⟨fun i => (grades (hl.localOK p i (mem_univ _))).valid _,hl.charge p t⟩

end TspWeighted
