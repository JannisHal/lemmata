module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Conflict

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A branch can be assigned a given free label with probability at
least 1000^(-(t+3)). We pay for conflicts before conditioning the mask. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer LinearLayer FiveLog
open BranchingSpread hiding trial
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {k t r : ℕ} {η δ : ℝ} {p : Panel F W s} {i : Fin k} {z : V}
  {w : Draw (Role k t) F} {D : Fin r × Bool → Bank V} {J : Fin r → Family V}

def freeMass (F : Finset V) (R : Finset V) (z : V) :=
  avg (fun x : ↥F => test (z ∉ R ∧ x.val ∉ R))

def available (D : Fin r × Bool → Bank V) (J : Fin r → Family V)
    (w : Draw (Role k t) F) (i : Fin k) (z : V) (u : Trial V) :=
  z ∉ u.mask ∧ z ∉ u.pad ∧ Allowed (conflict D J z u.mask) w i

def opened (D : Fin r × Bool → Bank V) (J : Fin r → Family V)
    (w : Draw (Role k t) F) (i : Fin k) (z : V) (u : Trial V) :=
  Disjoint u.mask (block (arm t i) w) ∧ available D J w i z u

def ground (N : Finset V) (w : Draw (Role k t) F) (i : Fin k) := N \ block (arm t i) w

def opening (t : ℕ) := (1/1000:ℝ)^(t+3)

lemma opening_le (t : ℕ) : opening t ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

variable [Nonempty ↥F]

lemma freeMass_avg (N F : Finset V) [Nonempty ↥F] (z : V) :
    1/64 ≤ ber N (7/8) (fun R => freeMass F R z) := by
  unfold freeMass
  rw [← ber_swap_avg N (fun x : ↥F => fun R => test (z ∉ R ∧ x.val ∉ R))]
  exact (avg_const (Ω := ↥F) _).ge.trans (avg_mono fun x => joint_miss N z x.val)

lemma open_lower (D : Fin r × Bool → Bank V) (J : Fin r → Family V) (i : Fin k)
    (t : ℕ) (z : V) (u : Trial V) :
    freeMass F u.mask z ≤
      1/128 + 1000000*mass2 F (conflict D J z u.mask) + test (z ∈ u.pad) +
        (1000:ℝ)^(t+2)*avg (fun w : Draw (Role k t) F => test (opened D J w i z u)) := by
  have hn : 0 ≤ (1000:ℝ)^(t+2)*avg (fun w : Draw (Role k t) F => test (opened D J w i z u)) :=
    mul_nonneg (by positivity) (avg_nn fun _ => test_nn _)
  have hc := mass2_nn F (conflict D J z u.mask)
  have ht := test_nn (z ∈ u.pad)
  have hu : freeMass F u.mask z ≤ 1 :=
    (avg_mono (fun x : ↥F => test_le (z ∉ u.mask ∧ x.val ∉ u.mask))).trans (avg_const _).le
  by_cases ha : 1/128 ≤ freeMass F u.mask z
  swap
  · linarith
  by_cases hb : mass2 F (conflict D J z u.mask) ≤ 1/1000000
  swap
  · linarith
  by_cases hp : z ∈ u.pad
  · rw [yes hp]
    linarith
  have hz : z ∉ u.mask := by
    intro he
    simp [freeMass,he,test,avg_const] at ha
    norm_num at ha
  have hv : 1/128 ≤ fresh F u.mask := by simpa [freeMass,fresh,hz] using ha
  have he : (1/1000:ℝ)^(t+2) ≤ avg (fun w : Draw (Role k t) F => test (opened D J w i z u)) :=
    (walk_count u.mask hv hb i t).trans (avg_mono (fun _ =>
      test_mono fun h => ⟨h.1,hz,hp,h.2⟩))
  have hh := mul_le_mul_of_nonneg_left he (by positivity : (0:ℝ) ≤ 1000^(t+2))
  rw [← mul_pow,show (1000:ℝ)*(1/1000) = 1 by norm_num,one_pow] at hh
  linarith

theorem average_opening (p : Panel F W s) (hm : 4*m ≤ s)
    (hr : ∀ j, PairRates F 1 K (J j) η) (hη : 0 ≤ η)
    (hz : ∑ j, load N K (D j) z ≤ δ)
    (hδ : 1000000*η*δ + padFee m s ≤ 1/256) (i : Fin k) (t : ℕ) :
    opening t ≤ avg (fun w : Draw (Role k t) F =>
      trial (ground N w i) F W m (fun u => test (available D J w i z u))) := by
  refine le_trans ?_ (avg_mono fun w => trial_lower N (block (arm t i) w) F W m
    (available D J w i z))
  let f := fun w : Draw (Role k t) F => fun u => test (opened D J w i z u)
  change opening t ≤ avg (fun w => trial N F W m (f w))
  rw [avg_trial _ _ _ _ f]
  have hf := hm.trans p.signal.ge
  have hw := hm.trans p.reserve.ge
  have he := trial_mono (N := N) (F := F) (W := W) (a := m)
    fun u _ => open_lower (F := F) D J i t z u
  rw [trial_add,trial_add,trial_add,trial_const _ hf hw,trial_scale,trial_scale,
    trial_mask _ hf hw (fun R => freeMass F R z),
    trial_mask _ hf hw (fun R => mass2 F (conflict D J z R))] at he
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 1000^(t+2) by positivity)
  rw [opening,pow_succ _ (t+2),← mul_assoc,← mul_pow,
    show (1000:ℝ)*(1/1000) = 1 by norm_num,one_pow]
  unfold f
  linarith [p.pad_charge hm N z,freeMass_avg N F z,conflict_mean hr hη hz]

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
