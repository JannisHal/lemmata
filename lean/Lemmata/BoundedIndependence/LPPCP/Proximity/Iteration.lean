module

public import Lemmata.BoundedIndependence.LPPCP.Proximity.Round
public import Lemmata.BoundedIndependence.OAI.Computability.UniqueGames.PCP.AmplificationIteration

/-! Doubling the number of rounds is harmless for polynomial size. The errors
on the way back decrease geometrically, so readout drift has a bounded sum. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open OAI.UniqueGamesTheorem.Foundations.PCP AmplificationIteration
namespace LPPCP.Near
variable {M K : ℕ} {C c : ℝ}

lemma splice {x y z : Cube M} {e f : ℝ} (hC : 0 < C) (he : e ≤ 2/3*f)
    (hx : dist x y / M ≤ C*f) (hy : dist y z / M ≤ 3*C*e) :
    dist x z / M ≤ 3*C*f := by
  have h := div_le_div_of_nonneg_right (dist_triangle x y z) (by positivity : (0:ℝ) ≤ M)
  rw [add_div] at h
  linarith only [h,hx,hy,mul_le_mul_of_nonneg_left he hC.le]

lemma iterate (hC : 0 < C) (hs : ∀ S : Marked M, ∃ R, Step K C c S R)
    (S : Marked M) (n : ℕ) :
    ∃ R : Marked M, R.size ≤ (K*K)^n * S.size ∧
      (∀ a, Good S.T a → ∃ b, Good R.T b ∧ R.word b = S.word a) ∧
      ∀ b, err R.T b < c → ∃ a, 2^n * err S.T a ≤ err R.T b ∧
        dist (R.word b) (S.word a) / M ≤ 3*C*err R.T b := by
  induction n with
  | zero =>
    refine ⟨S,by simp,fun a ha => ⟨a,ha,rfl⟩,fun b _ => ⟨b,by simp,?_⟩⟩
    rw [dist_self,zero_div]; exact mul_nonneg (by positivity) (err_nn _ _)
  | succ n ih =>
    obtain ⟨R,hsize,henc,hdec⟩ := ih
    obtain ⟨U,hU⟩ := hs R
    obtain ⟨V,hV⟩ := hs U
    refine ⟨V,?_,?_,?_⟩
    · apply hV.size.trans
      apply le_trans (Nat.mul_le_mul_left K (hU.size.trans (Nat.mul_le_mul_left K hsize)))
      exact le_of_eq (by ring)
    · intro a ha
      obtain ⟨b,hb,hb'⟩ := henc a ha
      obtain ⟨u,hu,hu'⟩ := hU.complete b hb
      obtain ⟨v,hv,hv'⟩ := hV.complete u hu
      exact ⟨v,hv,hv'.trans (hu'.trans hb')⟩
    · intro v hv
      obtain ⟨u,hu,du⟩ := hV.sound v hv
      obtain ⟨b,hb,db⟩ := hU.sound u (by linarith only [hu,hv,err_nn V.T v])
      obtain ⟨a,ha,da⟩ := hdec b (by linarith only [hb,hu,hv,err_nn V.T v])
      refine ⟨a,?_,splice hC hu du (splice hC hb db da)⟩
      rw [pow_succ]; linarith only [ha,hb,hu,err_nn V.T v]

namespace Marked

def Describes (S : Marked M) (P : Cube M → Prop) : Prop :=
  ∀ z, P z ↔ ∃ a, Good S.T a ∧ S.word a = z

lemma positive (S : Marked M) (hm : 0 < M) : 0 < S.size :=
  (hm.trans_le S.enough).trans_le (Nat.le_add_right ..)
end Marked

/-- Compile a six-local presentation into one in which every low-error proof
reads out a word close to the given property. No computational assumption. -/
theorem stable : ∃ (d : ℕ) (B c : ℝ), 0 < B ∧ 0 < c ∧
    ∀ {M : ℕ}, 0 < M → ∀ (P : Cube M → Prop) (S : Marked M), S.Describes P →
    ∃ R : Marked M, R.size ≤ (2*S.size)^d ∧
      (∀ z, P z → ∃ b, Good R.T b ∧ R.word b = z) ∧
      ∀ b, err R.T b < c → ∃ y, P y ∧ dist (R.word b) y / M ≤ B * err R.T b := by
  obtain ⟨K,C,c,_,hC,hc,hs⟩ := step
  let d := rounds (K*K)
  refine ⟨d+1,3*C,min c 1,by positivity,by positivity,?_⟩
  intro M hm P S hS
  let : Nonempty S.E := S.nonempty hm
  obtain ⟨R,hR,he,hd⟩ := iterate hC (hs hm) S (rounds S.size)
  refine ⟨R,hR.trans ?_,?_,?_⟩
  · rw [pow_succ]; exact Nat.mul_le_mul
      (blowup_rounds_le (S.positive hm) (rounds_large _).le) (by omega)
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := (hS z).mp hz
    exact he a ha
  · intro b hb
    obtain ⟨a,ha,ha'⟩ := hd b (lt_min_iff.mp hb).1
    have hl : (Fintype.card S.E:ℝ) ≤ 2 ^ rounds S.size := by
      exact_mod_cast (Nat.le_add_right (Fintype.card S.E) (Fintype.card S.X)).trans
        (rounds_large S.size).le
    have hg : Good S.T a := by
      apply good_of_lt
      rw [mul_comm]; exact ((mul_le_mul_of_nonneg_right hl (err_nn _ _)).trans ha).trans_lt
        (lt_min_iff.mp hb).2
    exact ⟨S.word a,(hS _).mpr ⟨a,hg,rfl⟩,ha'⟩
end LPPCP.Near
