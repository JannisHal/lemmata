module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Requests

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Once the pair of labels is fixed, the request and all the arm
positions outside this pair are on independent coordinates. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer LinearLayer FiveLog
open BranchingSpread hiding trial
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable [Fintype V] {k t : ℕ} {w : Draw (Role k t) F}
  {L : Family V} {P θ : ℝ} {i : Fin k} {h : Fin t} {D : Bank V} {ρ : ℝ}

def others (i : Fin k) (h : Fin t) := univ \ pair i h
def side (i : Fin k) (h : Fin t) := arm t i \ pair i h
def low (w : Draw (Role k t) F) (i : Fin k) (h : Fin t) := label w (x i h.castSucc)

lemma rest_others (i : Fin k) (h : Fin t) : rest i h ⊆ others i h :=
  fun _ hp => mem_sdiff.mpr ⟨mem_univ _,disjoint_left.mp (rest_pair i h) hp⟩

lemma side_others (i : Fin k) (h : Fin t) : side i h ⊆ others i h :=
  fun _ hp => mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hp).2⟩

lemma rest_le (i : Fin k) (h : Fin t) : (rest i h).card ≤ arity k t := by
  rw [arity,← card_role]
  exact card_le_univ _

def touches {I : Type} (U : Finset I) (w : Draw I F) (R : Finset V) :=
  ∑ a ∈ U, test (value w a ∈ R)

omit [DecidableEq V] [Fintype V] in
lemma touches_nn {I : Type} (U : Finset I) (w : Draw I F) (R : Finset V) :
    0 ≤ touches U w R := sum_nonneg fun _ _ => test_nn _

omit [DecidableEq V] [Fintype V] in
lemma touches_low {I : Type} {U : Finset I} {w : Draw I F} {R : Finset V}
    (hu : touches U w R < 1) (a : I) (ha : a ∈ U) : value w a ∉ R := by
  intro h
  exact not_lt.mpr (le_trans (yes h).ge
    (single_le_sum (f := fun a => test (value w a ∈ R)) (fun _ _ => test_nn _) ha)) hu

def loss (N W : Finset V) (B : Family V) (D : Rule V) (i : Fin k) (h : Fin t)
    (w : Draw (Role k t) F) :=
  ber N (7/8) (fun R => touches (side i h) w (D R)) +
    lifted (rest i h) (miss N F W (arity k t) B D) w

def danger (N W : Finset V) (B : Family V) (D : Bank V) (i : Fin k) (h : Fin t)
    (w : Draw (Role k t) F) :=
  if low w i h ∈ D.active then loss N W B (D.get (low w i h)) i h w else 0

lemma loss_nn (N W : Finset V) (B : Family V) (D : Rule V) (i : Fin k) (h : Fin t)
    (w : Draw (Role k t) F) : 0 ≤ loss N W B D i h w :=
  add_nonneg (ber_nonneg (by norm_num) (by norm_num) (fun _ _ => touches_nn _ _ _))
    (mul_nonneg (test_nn _) (miss_nn _ _ _ _ _ _ _))

lemma danger_nn (N W : Finset V) (B : Family V) (D : Bank V) (i : Fin k) (h : Fin t)
    (w : Draw (Role k t) F) : 0 ≤ danger N W B D i h w := by
  unfold danger
  split
  · exact loss_nn _ _ _ _ _ _ _
  · exact le_rfl

lemma loss_bound [Nonempty ↥F] (p : Panel F W s) (ha : 4*arity k t ≤ s)
    (ht : Valid D N (F ∪ W) s (arity k t) K ρ B) {v : V} (hv : v ∈ D.active)
    (i : Fin k) (h : Fin t) :
    avg (loss (F := F) N W B (D.get v) i h) ≤ (t+2)*((K:ℝ)/F.card) + 24*ρ := by
  unfold loss
  rw [avg_add]
  refine add_le_add ?_ ?_
  · rw [ber_swap_avg N (fun w R => touches (side i h) w (D.get v R))]
    refine le_trans ?_ (ber_const N (7/8) (((t:ℝ)+2)*(K/F.card))).le
    apply ber_mono (by norm_num) (by norm_num)
    intro R _
    unfold touches
    rw [avg_sum _ (fun a w => test (value w a ∈ D.get v R))]
    refine (sum_le_sum (fun a _ => (hit_label F a _).trans
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr (ht.get_card hv R)) (by positivity)))).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (card_le_card (sdiff_subset : side i h ⊆ arm t i)).trans (card_arm t i).le
  · have hb : (rest i h).card ≤ F.card :=
      (rest_le i h).trans (by rw [p.signal]; omega)
    refine (image_average _ _ hb _ (miss_nn _ _ _ _ _ _)).trans ?_
    have hk : 0 < k := Nat.zero_lt_of_lt i.isLt
    have hp : 0 < arity k t := Nat.mul_pos (by omega) hk
    refine le_trans ?_ (rule_pad (rest_le i h) ht p (Subset.refl _) hp ha hv)
    exact (trial_swap N F W _ _ (absence F W B (D.get v))).le

lemma new_other_labels (N W : Finset V) (B : Family V) (D : Bank V) (i : Fin k) (h : Fin t)
    (w v : Draw (Role k t) F) :
    danger N W B D i h (splice (others i h) w v) =
      if low w i h ∈ D.active then loss N W B (D.get (low w i h)) i h v else 0 := by
  have hx : low (splice (others i h) w v) i h = low w i h := by
    simp [low,label,value,splice,others,pair]
  have he (R : Finset V) : touches (side i h) (splice (others i h) w v) R =
      touches (side i h) v R := by
    refine sum_congr rfl fun a ha => ?_
    simp [value,splice,side_others i h ha]
  simp only [danger,hx,loss,lifted,he,block_in (rest_others i h)]

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
