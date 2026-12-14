module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Requests
public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Lift

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-!
Keep the original pool for each rule. Its error will be used through
padded requests, and is never compared via ratios of layer sizes.
-/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {ρ : ℝ} {z : V} {w : Bank V} {D : Rule V}

def Stored (N G : Finset V) (s a K : ℕ) (ρ : ℝ) (B : Family V) (D : Rule V) :=
  RuleFits K B D ∧ ∃ U, G ⊆ U ∧ U.card ≤ 3*s ∧
    ber N (7/8) (fun R => riskAt U (4*a) B (R ∪ D R)) ≤ ρ

lemma Stored.weaken {B' : Family V} (h : Stored N G s a K ρ B D)
    (hg : H ⊆ G) (hb : B ⊆ B') : Stored N H s a K ρ B' D := by
  obtain ⟨hfit,U,hs,hu,he⟩ := h
  refine ⟨fun R => ⟨(hfit R).1,?_⟩,U,hg.trans hs,hu,le_trans ?_ he⟩
  · intro x hx
    obtain ⟨S,hS,hm⟩ := mem_biUnion.mp ((hfit R).2 hx)
    exact mem_biUnion.mpr ⟨S,hb hS,hm⟩
  apply ber_mono (by norm_num) (by norm_num)
  intro R _
  apply layer_mono
  intro C _
  apply test_mono
  rintro hn ⟨Y,hy,h₁,h₂⟩
  exact hn ⟨Y,hb hy,h₁,h₂⟩

lemma Stored.avoid (h : Stored N G s a K ρ (omitLabel B z) D) (R : Finset V) :
    z ∉ D R := by
  intro hz
  obtain ⟨X,hX,h⟩ := mem_biUnion.mp ((h.1 R).2 hz)
  exact (mem_filter.mp hX).2 h

structure Valid (w : Bank V) (N G : Finset V) (s a K : ℕ) (ρ : ℝ) (B : Family V) : Prop where
  main : w.active ≠ ∅ → Stored N G s a K ρ B w.lead
  other : ∀ x ∈ w.active, Stored N G s a K ρ (omitLabel B x) (w.alt x)

lemma valid_empty (N G : Finset V) (s a K : ℕ) (ρ : ℝ) (B : Family V) :
    Valid (Bank.empty V) N G s a K ρ B := by constructor <;> simp [Bank.empty]

lemma Valid.shrink (h : Valid w N G s a K ρ B) (hg : H ⊆ G) :
    Valid w N H s a K ρ B :=
  ⟨fun hn => (h.main hn).weaken hg (Subset.refl _),
    fun _ hx => (h.other _ hx).weaken hg (Subset.refl _)⟩

lemma Valid.add (h : Valid w N G s a K ρ B) (hd : Stored N G s a K ρ (omitLabel B z) D) :
    Valid (w.add z D) N G s a K ρ B := by
  constructor
  · intro _
    by_cases he : w.active = ∅
    · simpa only [Bank.add,ite_eq_left he] using
        hd.weaken (Subset.refl _) (show omitLabel B z ⊆ B from filter_subset _ _)
    · simpa only [Bank.add,ite_eq_right he] using h.main he
  · intro x hx
    by_cases he : x = z
    · subst x
      simpa only [Bank.add,ite_true] using hd
    · simpa only [Bank.add,ite_eq_right he] using h.other x ((mem_insert.mp hx).resolve_left he)

lemma Valid.get_card (h : Valid w N G s a K ρ B) (hz : z ∈ w.active) (R : Finset V) :
    (w.get z R).card ≤ K := by
  rw [Bank.get]
  split
  · exact ((h.other z hz).1 R).1
  · exact ((h.main (Nonempty.ne_empty ⟨z,hz⟩)).1 R).1

lemma Valid.get_omit (h : Valid w N G s a K ρ B) (hz : z ∈ w.active) (R : Finset V) :
    z ∉ w.get z R := by
  rw [Bank.get]
  split
  · exact (h.other z hz).avoid R
  · assumption

variable [Fintype V]

def padCost (N F W : Finset V) (a : ℕ) (B : Family V) (D : Rule V) :=
  ber N (7/8) (fun R => padRisk F W a B (R ∪ D R))

lemma Stored.padded (h : Stored N G s a K ρ B D) (p : Panel F W s)
    (hf : F ∪ W ⊆ G) (ha : 0 < a) (hb : 4*a ≤ s) :
    padCost N F W a B D ≤ 12*ρ := by
  obtain ⟨_,U,hs,hu,he⟩ := h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 12))
  rw [← ber_scale]
  apply ber_mono (by norm_num) (by norm_num)
  intro R _
  exact pad_bound p.separate (hb.trans p.signal.ge) (hb.trans p.reserve.ge) ha
    (subset_union_left.trans (hf.trans hs)) (subset_union_right.trans (hf.trans hs))
    (by rw [p.signal]; exact hu) _ _

lemma Valid.get_risk (h : Valid w N G s a K ρ B) (p : Panel F W s)
    (hf : F ∪ W ⊆ G) (ha : 0 < a) (hb : 4*a ≤ s) (hz : z ∈ w.active) :
    padCost N F W a B (w.get z) ≤ 24*ρ := by
  have h₁ := (h.main (Nonempty.ne_empty ⟨z,hz⟩)).padded p hf ha hb
  have h₂ := ((h.other z hz).weaken (Subset.refl _)
    (show omitLabel B z ⊆ B from filter_subset _ _)).padded p hf ha hb
  refine le_trans ?_ ((add_le_add h₁ h₂).trans (by linarith))
  unfold padCost
  rw [← ber_plus]
  apply ber_mono (by norm_num) (by norm_num)
  intro R _
  have nn (Y : Finset V) : 0 ≤ padRisk F W a B Y :=
    layer_nonneg fun _ _ => layer_nonneg fun _ _ => layer_nonneg fun _ _ => test_nn _
  simp only [Bank.get]
  split
  · exact le_add_of_nonneg_left (nn _)
  · exact le_add_of_nonneg_right (nn _)

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
