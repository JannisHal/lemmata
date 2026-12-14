module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Mask

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Charge an ordered pair using the measured load of the rule that
would actually be switched on. Both sets of rules are included. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer LinearLayer FiveLog
open BranchingSpread hiding trial
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t r : ℕ} {η δ : ℝ} {p : Panel F W s} {i : Fin k} {z : V}
  {w : Draw (Role k t) F} {D : Fin r × Bool → Bank V} {J : Fin r → Family V}

def listedPair (L : Family V) (x y : V) := ∃ E ∈ L, 2 ≤ E.card ∧ E ⊆ ({x,y} : Finset V)

def conflict (D : Fin r × Bool → Bank V) (J : Fin r → Family V)
    (z : V) (R : Finset V) (x y : V) :=
  ∃ b, listedPair (J b.1) x y ∧ Used (D b) x z R

lemma of_special {L M : Family V} (hl : L ⊆ M) {h : Fin t} (hs : special L i h w) :
    listedPair M (label w (x i h.castSucc)) (label w (x i h.succ)) := by
  obtain ⟨E,he,hn,hs⟩ := hs
  refine ⟨E,hl he,hn,?_⟩
  simpa [block,pair,label] using hs

variable [Nonempty ↥F]

lemma charge_pair {L : Family V} (hr : PairRates F 1 K L η) (D : Bank V)
    (R : Finset V) (z : V) :
    avg (fun a : ↥F => avg (fun b : ↥F => test (listedPair L a.val b.val) *
      test (Used D a.val z R))) ≤ η*costAt K D R z := by
  let i := (0 : Fin 1)
  let u := LinearLayer.mid (LinearLayer.x i)
  let v := LinearLayer.mid (LinearLayer.y i)
  have hn : u ≠ v := by simp [u,v,LinearLayer.mid,LinearLayer.x,LinearLayer.y]
  rw [← two_coords u v hn (fun a b : ↥F => test (listedPair L a.val b.val) *
    test (Used D a.val z R))]
  simpa only [u,v,listedPair,useCharge,LinearLayer.special,Hit,LinearLayer.pair,
    block,image_insert,image_singleton,LinearLayer.label,value] using use_at hr D i z R

lemma conflict_charge (hr : ∀ j, PairRates F 1 K (J j) η) (D : Fin r × Bool → Bank V)
    (R : Finset V) (z : V) :
    mass2 F (conflict D J z R) ≤ ∑ b, η*costAt K (D b) R z := by
  let g := fun b : Fin r × Bool => fun x y : ↥F =>
    test (listedPair (J b.1) x.val y.val)*test (Used (D b) x.val z R)
  have hn (x y : ↥F) (b) (_ : b ∈ univ) : 0 ≤ g b x y := mul_nonneg (test_nn _) (test_nn _)
  have hh (x y : ↥F) : test (conflict D J z R x.val y.val) ≤ ∑ b, g b x y := by
    by_cases h : conflict D J z R x.val y.val
    · obtain ⟨b,hb,hu⟩ := h
      refine (test_le _).trans (le_trans ?_ (single_le_sum (hn x y) (mem_univ b)))
      simp [g,yes hb,yes hu]
    rw [no h]
    exact sum_nonneg (hn x y)
  refine (avg_mono (fun x => avg_mono (hh x))).trans ?_
  simp only [avg_sum _ (fun b y => g b _ y),avg_sum _ (fun b x => avg (g b x))]
  exact sum_le_sum fun b _ => charge_pair (hr b.1) (D b) R z

lemma conflict_mean (hr : ∀ j, PairRates F 1 K (J j) η)
    (hη : 0 ≤ η) (hz : ∑ j, load N K (D j) z ≤ δ) :
    ber N (7/8) (fun R => mass2 F (conflict D J z R)) ≤ η*δ := by
  refine (ber_mono (by norm_num) (by norm_num) (fun R _ => conflict_charge hr D R z)).trans ?_
  rw [ber_sum _ (fun b R => η*costAt K (D b) R z)]
  simp only [ber_scale,← mul_sum]
  exact mul_le_mul_of_nonneg_left hz hη

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
