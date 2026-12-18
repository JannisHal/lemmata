module

public import Lemmata.BoundedIndependence.LPPCP.Proximity.Cloud
public import Lemmata.BoundedIndependence.LPPCP.Proximity.Power

/-! One pointwise Dinur round. Below the cap, one rejected fraction pays
simultaneously for twice the previous error and for the readout drift. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open OAI.UniqueGamesTheorem.Foundations.PCP
open PoweringWalks PoweringLabels PoweringOpinions PoweringTest PoweringSoundness
namespace LPPCP.Near
namespace Power

abbrev radius := center (Fintype.card Lab) FinalConstants.windowHalf

private lemma small {x y : ℝ} (hx : 0 ≤ x) (hy : y < FinalConstants.cap)
    (h : gain (Fintype.card Lab) FinalConstants.windowHalf (31/32) *
      min x (1 / ((2*radius+1:ℕ):ℝ)) ≤ 2048 * y) :
    12 * Preprocessing.sizeFactor * x ≤ y := by
  have he := PoweringFinalConstants.scaled_bound_eq x
  have hs : (1:ℝ) ≤ Preprocessing.sizeFactor := by exact_mod_cast Preprocessing.sizeFactor_positive
  have hu : 12 * Preprocessing.sizeFactor * min x FinalConstants.cap ≤ y := by
    have hm := mul_le_mul_of_nonneg_right FinalConstants.gain_large
      (le_min hx FinalConstants.cap_positive.le)
    unfold radius at h; linarith only [hm,he,h]
  rcases le_total x FinalConstants.cap with h'|h'
  · rwa [min_eq_left h'] at hu
  rw [min_eq_right h'] at hu
  nlinarith only [hu,hy,FinalConstants.cap_positive,
    mul_le_mul_of_nonneg_right hs FinalConstants.cap_positive.le]

theorem sound {V D : Type} [Fintype V] [Fintype D] [Nonempty V] [Nonempty D]
    (G : PortGraph V D) (P : Edge V (Bool × D) → Lab → Lab → Bool)
    (hr : ∀ e a b, P ((lazyGraph G).rot e) b a = P e a b)
    (hs : SpectralReturn.SpectralCertificate (lazyGraph G) (31/32:ℝ))
    [Fintype (Letter (Bool × D) radius)] [DecidableEq (Letter (Bool × D) radius)]
    (b : Bits V (Bool × D) radius → Bool) (hb : err (tests (lazyGraph G) P radius) b < FinalConstants.cap) :
    12 * Preprocessing.sizeFactor *
      (((baseGraph (lazyGraph G) P hr).rejectionCount (read (lazyGraph G) radius b) : ℝ) /
        Fintype.card (Edge V (Bool × D))) ≤ err (tests (lazyGraph G) P radius) b := by
  apply small (by positivity) hb
  rw [← PoweringCounting.base_edgeDensity_eq_rejection_count]
  let L := lazyGraph G
  let sel := classicalSelector L (2*radius+1)
  let ℓ := AlphabetGraph.decodedLabeling b
  let x := decodedError L P (2*radius) radius sel ℓ (fun _ => false)
  by_cases hx : 0 < x
  · have h := rejection_lower_bound G _ hs P hr FinalConstants.windowHalf
      FinalConstants.windowHalf_positive sel ℓ (fun _ => false) hx
    exact h.trans (alphabet_bound L P radius b)
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos
      (PoweringGap.gain_nonneg _ _ _ hs.lt_one) (min_le_of_left_le (le_of_not_gt hx)))
      (mul_nonneg (by norm_num) (err_nn _ _))
end Power

private lemma budget {u : ℝ} {e w r : ℕ} (he : 0 < e) (hw : 0 < w)
    (hsize : w ≤ Preprocessing.sizeFactor * (12 * e))
    (hr : 12 * Preprocessing.sizeFactor * ((r:ℝ)/w) ≤ u) : (r:ℝ) ≤ u * e := by
  have he' : (0:ℝ) < e := by positivity
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at hr
  have hk : (0:ℝ) < Preprocessing.sizeFactor := by exact_mod_cast Preprocessing.sizeFactor_positive
  have hu := nonneg_of_mul_nonneg_left (le_trans (by positivity) hr) (by positivity : (0:ℝ) < w)
  have hs : (w:ℝ) ≤ Preprocessing.sizeFactor * (12 * (e:ℝ)) := by exact_mod_cast hsize
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 12 * Preprocessing.sizeFactor)
  exact hr.trans ((mul_le_mul_of_nonneg_left hs hu).trans_eq (by ring))

open Power Inc

/-- The nonuniform size constants and the local address type are fixed before
choosing any verifier. Ordinary PCP soundness alone would not give `Boost`. -/
theorem boost : ∃ (I : Type) (_ : Fintype I) (_ : Nonempty I) (D : ℕ) (c : ℝ),
    0 < c ∧ Boost I D c := by
  classical
  let radius := Power.radius
  let W := Preprocessing.Port
  let A := Letter W radius
  let : Fintype A := Fintype.ofFinite _
  let : DecidableEq A := Classical.decEq _
  let K := 2 * Fintype.card W ^ (2*radius+1) * (Fintype.card (AlphabetGraph.LocalEvent A) +
      2 ^ (Fintype.card A * Fintype.card A)) + 2 ^ Fintype.card A
  let D := K * (ExpanderFamily.growth ^ 2 * 12)
  refine ⟨Index W radius,inferInstance,inferInstance,D,FinalConstants.cap,FinalConstants.cap_positive,?_⟩
  intro E X _ _ _ T
  let G := Overlay.originalPortGraph (Preprocessing.overlayGraph (base T))
  let L := lazyGraph G
  let Q := tests L (P T).accepts radius
  let v := fun e => (view L radius (marker T e)).map (fun ℓ => ℓ 0)
  have hV := Inc.lower T
  let : Nonempty (V T) := Fintype.card_pos_iff.mp (Fintype.card_pos.trans_le hV)
  obtain ⟨h₁,h₂⟩ := Power.size (V := V T) (D := W) radius
  refine ⟨Events (V T) W radius, Bits (V T) W radius, inferInstance,inferInstance,Q,v,
    hV.trans h₁, h₂.trans ?_,?_,?_⟩
  · have h := Preprocessing.vertex_count_le (base T)
    rw [QueryIncidence.card_dart] at h
    change K * _ ≤ K * (ExpanderFamily.growth ^ 2 * 12) * _
    rw [mul_assoc K, mul_assoc (ExpanderFamily.growth ^ 2)]
    exact Nat.mul_le_mul_left _ h
  · intro a ha
    obtain ⟨ℓ,hℓ,hm⟩ := Inc.complete T a ha
    obtain ⟨b,hb,hb'⟩ := Power.complete L (P T).accepts radius ℓ hℓ
    refine ⟨b,hb,?_⟩; intro e
    change (view L radius (marker T e)).get b 0 = _
    rw [get_view,hb',hm]
  · intro b hb
    let ℓ := read L radius b
    have hs := Power.sound G (P T).accepts (Preprocessing.accepts_reverse (base T))
      (Preprocessing.spectral_certificate (base T)) b hb
    have hr : ((P T).rejectionCount ℓ : ℝ) ≤ err Q b * Fintype.card E :=
      budget Fintype.card_pos Fintype.card_pos (upper T) hs
    obtain ⟨a,ha,ha'⟩ := Inc.decode T ℓ
    refine ⟨a,?_,?_⟩
    · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < Fintype.card E)
      rw [mul_assoc,err_mul]; exact le_trans (by exact_mod_cast ha) hr
    · have he : (fun e => (v e).get b) = fun e => ℓ (marker T e) 0 := by
        funext e; exact congrFun (get_view L radius (marker T e) b) 0
      rw [he]; exact le_trans (Nat.cast_le.mpr ha') hr
end LPPCP.Near
