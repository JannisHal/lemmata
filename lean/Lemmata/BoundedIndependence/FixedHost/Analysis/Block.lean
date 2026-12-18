module

public import Lemmata.BoundedIndependence.FixedHost.Analysis.Budget
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank
open Finset
open scoped BigOperators symmDiff

variable {I : Type} [DecidableEq I] [Fintype I]

open Real (exp)

namespace Split

def time (p v : ℝ) (i : ℕ) := span i * v / (2*p)
def decay (n : ℕ) := (1/2:ℝ)^n
def rest (v t : ℝ) (W : Field I) (F : Frame I) (x : Cube I) : ℝ :=
  heat v W x - heat (v-t) F.mass x

/-- Child subproblems may be handed a relative error increasing with
the fraction of duration they have already consumed. -/
def Children (I : Type) [DecidableEq I] [Fintype I] (a L : ℝ)
    (n : ℕ) (p v k : ℝ) : Prop :=
  ∀ i : ℕ, span i ≤ p → ∀ E : Field I, (∀ x, 0 ≤ E x) →
    Fits a L n (heat (v-time p v i) E)
      (fun x => k * (1 + span i / p) * heat (v-time p v i) E x) (decay n * len E)

def Block (a L : ℝ) (n : ℕ) (p v k : ℝ) (W : Field I) (i : ℕ) : Prop :=
  ∃ F : Frame I, Smooth F (time p v i / 2) (limit i) (heat (time p v i) W) ∧
    (∀ x, F.mass x ≤ heat (time p v i) W x) ∧
    Fits a L n (rest v (time p v i) W F)
      (fun x => k * (rest v (time p v i) W F x + ((1+spent i)/p) * heat v W x))
      (decay n * (2/5 + spent i) * len W)

variable {a L p v k : ℝ} {n i : ℕ} {W : Field I}
lemma decay_pos (n : ℕ) : 0 < decay n := by unfold decay; positivity
lemma time_pos (hp : 0 < p) (hv : 0 < v) (i : ℕ) : 0 < time p v i :=
  div_pos (mul_pos (span_pos _) hv) (by positivity)
lemma time_le (hp : 0 < p) (hv : 0 < v) (hi : span i ≤ p) : time p v i ≤ v/2 := by
  rw [time,div_le_iff₀ (by positivity)]
  nlinarith
lemma time_next (p v : ℝ) (i) : time p v (i+1) = time p v i + time p v i := by
  rw [time,span_step,time]
  ring

lemma heat_relay (v t : ℝ) (W : Field I) : heat (v-t) (heat t W) = heat v W := by
  rw [heat_comp,add_sub_cancel]

lemma heat_under {E : Field I} {c t : ℝ} (ht : t ≤ v)
    (he : ∀ x, E x ≤ c * heat t W x) (x : Cube I) :
    heat (v-t) E x ≤ c * heat v W x := by
  have hh := heat_mono (sub_nonneg.mpr ht) he x
  simpa only [heat_mul,heat_relay] using hh

lemma heat_under_one {E : Field I} {t : ℝ} (ht : t ≤ v)
    (he : ∀ x, E x ≤ heat t W x) (x : Cube I) :
    heat (v-t) E x ≤ heat v W x := by
  have hh := heat_mono (sub_nonneg.mpr ht) he x
  rwa [heat_relay] at hh

lemma block_zero (hp : 1 ≤ p) (hv : 0 < v) (hk : 0 ≤ k) (hw : ∀ x, 0 ≤ W x)
    (hc : Children I a L n p v k) : Block a L n p v k W 0 := by
  have hp0 : 0 < p := by linarith
  let t := time p v 0
  let F := Frame.single (rootField W)
  let A := F.cut (rho t) 0
  let E := F.tail (rho t) 0
  have hf : F.mass = W := root_mass hw
  have ht : 0 ≤ t := (time_pos hp0 hv 0).le
  have ht' : t ≤ v := (time_le hp0 hv (i := 0) hp).trans (by linarith)
  have he : heat (v-t) E = rest v t W A := by
    funext x
    change heat (v-t) (fun y => heat t F.mass y - A.mass y) x = _
    simp only [heat_sub,hf,heat_relay,rest]
  have hs : Smooth A t 0 (heat t W) :=
    smooth_cut ht F (by rw [hf]; exact fun _ => le_rfl)
  have hl : limit 0 = 0 := by norm_num [limit,span,dec]
  refine ⟨A,?_,?_,?_⟩
  · rw [hl]
    exact hs.widen (heat_nn ht hw) (by linarith : 0 ≤ t/2)
      (by linarith) le_rfl (fun _ => le_rfl)
  · intro x
    have hh := F.mass_cut _ x (rho_sq ht) 0
    rw [hf] at hh
    exact hh
  · have hh := hc 0 hp E (F.tail_nn _ · (rho_sq ht) 0)
    change Fits a L n (heat (v-t) E) (fun x => k * (1+span 0/p) * heat (v-t) E x)
      (decay n * len E) at hh
    rw [he] at hh
    have hu (x) : rest v t W A x ≤ heat v W x :=
      sub_le_self _ (heat_nn (sub_nonneg.mpr ht') A.mass_nn x)
    refine hh.relax (fun x => ?_) ?_
    · change k * (1+span 0/p) * rest v t W A x ≤
        k * (rest v t W A x + ((1+spent 0)/p) * heat v W x)
      rw [show spent 0 = 0 by norm_num [spent],show span 0 = 1 by rfl]
      have h := mul_le_mul_of_nonneg_left (hu x) (by positivity : 0 ≤ 1 / p)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hk
      linarith
    · rw [show spent 0 = 0 by norm_num [spent],add_zero,mul_assoc]
      exact mul_le_mul_of_nonneg_left (variance_len hw ht) (decay_pos n).le

lemma budget_step (hp : 0 < p) (hk : 0 ≤ k) (i : ℕ) {x u z : ℝ} (hz : 0 ≤ z)
    (hu : u ≤ loss i * z) :
    k * (x + (1+spent i)/p * z) + k * (1+span (i+1)/p) * u ≤
    k * ((x+u)+(1+spent (i+1))/p * z) := by
  have hh : span (i+1) * u ≤ (spent (i+1) - spent i)*z := by
    refine (mul_le_mul_of_nonneg_left hu (span_pos _).le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (spend_step i) hz
  rw [mul_assoc k (1+span (i+1)/p),← mul_add]
  apply mul_le_mul_of_nonneg_left _ hk
  field_simp
  linarith

lemma norm_step {E : Field I} (i : ℕ) (he : len E ≤ loss i * len W) :
    decay n * (2/5+spent i) * len W + decay n * len E ≤
    decay n * (2/5+spent (i+1)) * len W := by
  rw [mul_assoc,← mul_add,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (decay_pos _).le
  linarith [mul_le_mul_of_nonneg_right (spend_norm i) (len_nn W)]

lemma block_step (hp : 0 < p) (hv : 0 < v) (hk : 0 ≤ k) (hw : ∀ x, 0 ≤ W x)
    (hc : Children I a L n p v k) (hi : span (i+1) ≤ p)
    (h : Block a L n p v k W i) : Block a L n p v k W (i+1) := by
  obtain ⟨F,hs,hm,hf⟩ := h
  let t := time p v i
  let A := F.cut (rho t) (limit (i+1))
  let E := F.tail (rho t) (limit (i+1))
  have ht := (time_pos hp hv i).le
  have hr : t+t ≤ v := by
    rw [show t+t = time p v (i+1) from (time_next _ _ _).symm]
    linarith [time_le hp hv hi]
  have hs' : Smooth A t (limit (i+1)) (heat (t+t) W) := by
    rw [← heat_comp]
    exact smooth_cut ht F hm
  have he (x) : 0 ≤ E x := F.tail_nn _ x (rho_sq ht) _
  have he' (x) : E x ≤ loss i * heat (t+t) W x := by
    rw [← heat_comp]
    exact discard ht i hs (heat_nn ht hw) x
  have hl : len E ≤ loss i * len W := by
    refine (len_mono he he').trans ?_
    rw [len_mul (loss_pos i).le]
    exact mul_le_mul_of_nonneg_left (len_heat (add_nonneg ht ht) W) (loss_pos _).le
  have heq : rest v (t+t) W A =
      fun x => rest v t W F x + heat (v-(t+t)) E x := by
    have hh : E = fun y => heat t F.mass y - A.mass y := rfl
    funext x
    simp only [rest,hh,heat_sub,heat_comp,show t+(v-(t+t)) = v-t by ring]
    ring
  have hd := hc (i+1) hi E he
  rw [time_next] at hd
  refine ⟨A,?_,?_,?_⟩
  · rw [time_next,show (time p v i + time p v i)/2 = t by unfold t; ring]
    exact hs'
  · intro x
    rw [time_next,← heat_comp]
    exact (F.mass_cut _ _ (rho_sq ht) _).trans (heat_mono ht hm x)
  · rw [time_next,heq]
    exact (hf.plus hd).relax
      (fun x => budget_step hp hk i (heat_nn hv.le hw x) (heat_under hr he' x))
      (norm_step i hl)

lemma block (hp : 0 < p) (hv : 0 < v) (hk : 0 ≤ k) (hw : ∀ x, 0 ≤ W x)
    (hc : Children I a L n p v k) (hi : span i ≤ p) : Block a L n p v k W i := by
  induction i with
  | zero => exact block_zero hi hv hk hw hc
  | succ i ih =>
    exact block_step hp hv hk hw hc hi (ih ((span_mono (Nat.le_succ i)).trans hi))

end Split
end FixedHost.Rank
