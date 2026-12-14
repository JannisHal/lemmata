module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Owners

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Uniformly over requests of length at most a, keep both auxiliary
samples at length 4a. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer LinearLayer FiveLog
open BranchingSpread hiding trial
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable [Fintype V]
def samples (F W : Finset V) (d a : ℕ)
    (f : Finset V → Finset V → Finset V → ℝ) :=
  layer F d (fun C => layer F (4*a) (fun J => layer W (4*a) (f C J)))

omit [DecidableEq V] [Fintype V] in
lemma samples_mono {f g : Finset V → Finset V → Finset V → ℝ}
    (h : ∀ C ∈ F.powersetCard d, ∀ J ∈ F.powersetCard (4*a),
      ∀ T ∈ W.powersetCard (4*a), f C J T ≤ g C J T) :
    samples F W d a f ≤ samples F W d a g :=
  layer_mono fun C hc => layer_mono fun J hj => layer_mono (h C hc J hj)

lemma samples_avg (F W : Finset V) (d a : ℕ)
    (f : Finset V → Finset V → Finset V → ℝ) :
    samples F W d a (fun C J T => avg (fun p : ↥(perms F) =>
      avg (fun q : ↥(perms W) => f (push p C) (push p J) (push q T)))) =
        samples F W d a f := by
  unfold samples
  simp_rw [layer_avg]
  apply avg_one
  intro p
  apply avg_one
  intro q
  have he (C J : Finset V) := push_layer q W (4*a) (f C J)
  simp_rw [he,push_ground]
  have he' (C : Finset V) := push_layer p F (4*a) (fun J => layer W (4*a) (f C J))
  simp_rw [he',push_ground]
  rw [push_layer p F d (fun C => layer F (4*a) (fun J => layer W (4*a) (f C J))),push_ground]

def padRisk (F W : Finset V) (d a : ℕ) (B : Family V) (R : Finset V) :=
  samples F W d a (fun C J T => test (Miss B (auxiliary F W J T R) C))

lemma one_request (hd : d ≤ a) (h : Disjoint F W) (hf : 4*a ≤ F.card) (hw : 4*a ≤ W.card)
    (he : E.card = 4*a) (hh : a ≤ (E ∩ F).card) (B : Family V) (R : Finset V) :
    padRisk F W d a B R ≤
     avg (fun p : ↥(perms F) => avg (fun q : ↥(perms W) => test (Miss B R (move p q E)))) := by
  rw [padRisk,← samples_avg]
  let v := avg (fun p : ↥(perms F) => avg (fun q : ↥(perms W) => test (Miss B R (move p q E))))
  have hconst : samples F W d a (fun _ _ _ => v) = v := by
    simp only [samples,layer_const hf,layer_const hw,layer_const (show d ≤ F.card by omega)]
  refine le_trans (samples_mono (g := fun _ _ _ => v) ?_) hconst.le
  intro C hc J hj T ht
  obtain ⟨hc,hc'⟩ := mem_powersetCard.mp hc
  obtain ⟨hj,hj'⟩ := mem_powersetCard.mp hj
  obtain ⟨ht,ht'⟩ := mem_powersetCard.mp ht
  obtain ⟨p,q,h₁,h₂,h₃⟩ := arrange h hc hj ht (hc'.le.trans (hd.trans hh))
    (he.trans hj'.symm).le (he.trans ht'.symm).le
  exact (avg_mono (fun u => avg_mono (fun v' => transfer_miss h h₁ h₂ h₃ u v' B R))).trans
    (rotate h p q (fun D => test (Miss B R D)) E).le

theorem pad_bound (hd : d ≤ a) (h : Disjoint F W) (hf : 4*a ≤ F.card) (hw : 4*a ≤ W.card)
    (ha : 0 < a) (hfg : F ⊆ G) (hwg : W ⊆ G) (hg : G.card ≤ 3*F.card)
    (B : Family V) (R : Finset V) :
    padRisk F W d a B R ≤ 12 * riskAt G (4*a) B R := by
  have hr : 0 ≤ padRisk F W d a B R :=
    layer_nonneg fun _ _ => layer_nonneg fun _ _ => layer_nonneg fun _ _ => test_nn _
  have hm := hf.trans (card_le_card hfg)
  have hu :
      layer G (4*a) (fun E => ((E ∩ F).card:ℝ) * padRisk F W d a B R) ≤
       layer G (4*a) (fun E => (a:ℝ) * padRisk F W d a B R + (4*a:ℝ) *
         avg (fun p : ↥(perms F) => avg (fun q : ↥(perms W) =>
             test (Miss B R (move p q E))))) := by
    apply layer_mono
    intro E he
    have hc := (mem_powersetCard.mp he).2
    by_cases hh : a ≤ (E ∩ F).card
    · have hle : ((E ∩ F).card:ℝ) ≤ 4*a := by
        exact_mod_cast (card_le_card inter_subset_left).trans hc.le
      refine le_add_of_nonneg_of_le (by positivity) ?_
      exact mul_le_mul hle (one_request hd h hf hw hc hh B R) hr (by positivity)
    refine le_add_of_le_of_nonneg
      (mul_le_mul_of_nonneg_right (by exact_mod_cast (le_of_not_ge hh)) hr) ?_
    apply mul_nonneg (by positivity)
    apply avg_nn
    intro p
    exact avg_nn (fun q => test_nn _)
  rw [layer_post,layer_overlap hm hfg,layer_add,layer_const hm,layer_scale,
      move_mean hfg hwg (4*a) (fun D => test (Miss B R D))] at hu
  have hgp : (0:ℝ) < G.card := by exact_mod_cast (show 0 < G.card by omega)
  have hl : 4*(a:ℝ)/3 ≤ F.card * (((4*a:ℕ):ℝ)/G.card) := by
    have hc : (G.card:ℝ) ≤ 3*F.card := by exact_mod_cast hg
    push_cast
    field_simp
    linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α := ℝ) a)]
  unfold riskAt
  apply le_of_mul_le_mul_left _ (show 0 < (a:ℝ) by positivity)
  linarith [mul_le_mul_of_nonneg_right hl hr]

variable {D : Rule V} {w : Bank V} {z : V} {ρ : ℝ}
def padCost (N F W : Finset V) (d a : ℕ) (B : Family V) (D : Rule V) :=
  ber N (7/8) (fun R => padRisk F W d a B (R ∪ D R))

lemma store_pad (hd : d ≤ a) (h : Stored N G s a K ρ B D) (p : Panel F W s)
    (hf : F ∪ W ⊆ G) (ha : 0 < a) (hb : 4*a ≤ s) :
    padCost N F W d a B D ≤ 12*ρ := by
  obtain ⟨_,U,hs,hu,he⟩ := h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 12))
  rw [← ber_scale]
  apply ber_mono (by norm_num) (by norm_num)
  intro R _
  exact pad_bound hd p.separate (hb.trans p.signal.ge) (hb.trans p.reserve.ge) ha
    (subset_union_left.trans (hf.trans hs)) (subset_union_right.trans (hf.trans hs))
    (by rw [p.signal]; exact hu) _ _

lemma rule_pad (hd : d ≤ a) (h : Valid w N G s a K ρ B) (p : Panel F W s)
    (hf : F ∪ W ⊆ G) (ha : 0 < a) (hb : 4*a ≤ s) (hz : z ∈ w.active) :
    padCost N F W d a B (w.get z) ≤ 24*ρ := by
  have h₁ := store_pad hd (h.main (Nonempty.ne_empty ⟨z,hz⟩)) p hf ha hb
  have h₂ := store_pad hd ((h.other z hz).weaken (Subset.refl _)
    (show omitLabel B z ⊆ B from filter_subset _ _)) p hf ha hb
  refine le_trans ?_ ((add_le_add h₁ h₂).trans (by linarith))
  unfold padCost
  rw [← ber_plus]
  apply ber_mono (by norm_num) (by norm_num)
  intro R _
  have nn (Y : Finset V) : 0 ≤ padRisk F W d a B Y :=
    layer_nonneg fun _ _ => layer_nonneg fun _ _ => layer_nonneg fun _ _ => test_nn _
  simp only [Bank.get]
  split
  · exact le_add_of_nonneg_left (nn _)
  · exact le_add_of_nonneg_right (nn _)

omit [Fintype V] in
lemma trial_swap (N F W : Finset V) (d a : ℕ)
    (f : Finset V → Trial V → ℝ) :
    layer F d (fun C => trial N F W a (f C)) =
      ber N (7/8) (fun R => samples F W d a (fun C J T => f C ⟨R,J,T⟩)) := by
  unfold trial samples layer ber
  rw [sum_comm,sum_div]
  apply sum_congr rfl
  intro R _
  rw [← mul_sum,mul_div_assoc]

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
