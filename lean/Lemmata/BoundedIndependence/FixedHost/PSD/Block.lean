module

public import Lemmata.BoundedIndependence.FixedHost.PSD.Budget
public import Mathlib

@[expose] public section

namespace Lemmata.BoundedIndependence
noncomputable section
namespace FixedHost.Rank.PSD
open Finset Matrix
open scoped BigOperators MatrixOrder
open Real (exp)

open Split (time decay span limit spent loss span_pos span_mono time_pos time_le
  time_next decay_pos heat_relay discard loss_pos heat_under budget_step norm_step)

variable {I R : Type} [DecidableEq I] [Fintype I] [Fintype R]

def rest (v t : ℝ) (W : Forms I R) (F : Bundle I R) : Forms I R :=
  fun w => Split.rest v t (W w) (F.slice w)

def Children (I R : Type) [DecidableEq I] [Fintype I] [Fintype R] (a L : ℝ)
    (n : ℕ) (p v k : ℝ) : Prop :=
  ∀ i : ℕ, span i ≤ p → ∀ (E : Forms I R) (g : Field I),
    Positive E → (∀ x, 0 ≤ g x) → Dominates E g →
    Fits a L n (diffuse (v-time p v i) E)
      (fun w x => k * (1 + span i / p) * heat (v-time p v i) (E w) x) (decay n * len g)

def Block (a L : ℝ) (n : ℕ) (p v k : ℝ) (W : Forms I R) (g : Field I) (i : ℕ) : Prop :=
  ∃ F : Bundle I R,
    (∀ w, Smooth (F.slice w) (time p v i / 2) (limit i) (heat (time p v i) (W w))) ∧
    (∀ w x, F.form w x ≤ heat (time p v i) (W w) x) ∧
    Fits a L n (rest v (time p v i) W F)
      (fun w x => k * (rest v (time p v i) W F w x + ((1+spent i)/p) * heat v (W w) x))
      (decay n * (2/5 + spent i) * len g)

variable {a L p v k : ℝ} {n i : ℕ} {W : Forms I R} {g : Field I}

lemma block_zero (hp : 1 ≤ p) (hv : 0 < v) (hk : 0 ≤ k) (hw : Positive W)
    (hg : ∀ x, 0 ≤ g x) (hd : Dominates W g)
    (hc : Children I R a L n p v k) : Block a L n p v k W g 0 := by
  have hp0 : 0 < p := by linarith
  let t := time p v 0
  obtain ⟨B,hB,hf⟩ := hw.root
  let F := asBundle B
  let A := F.cut (rho t) 0
  let E := F.tail (rho t) 0
  have hf' (w) : (F.slice w).mass = W w := congrFun hf w
  have ht : 0 ≤ t := (time_pos hp0 hv 0).le
  have ht' : t ≤ v := (time_le hp0 hv (i := 0) hp).trans (by linarith)
  have he : diffuse (v-t) E = rest v t W A := by
    funext w x
    change heat (v-t) (fun y => heat t (F.slice w).mass y - (A.slice w).mass y) x =
      Split.rest v t (W w) (A.slice w) x
    simp only [heat_sub,hf',heat_relay,Split.rest]
  refine ⟨A,?_,?_,?_⟩
  · intro w
    have hs : Smooth (A.slice w) t 0 (heat t (W w)) :=
      smooth_cut ht (F.slice w) (by rw [hf']; exact fun _ => le_rfl)
    rw [show limit 0 = 0 by norm_num [limit,span,Split.dec]]
    exact hs.widen (heat_nn ht (hw.nn w)) (by linarith : 0 ≤ t/2)
      (by linarith) le_rfl (fun _ => le_rfl)
  · intro w x
    have hh := (F.slice w).mass_cut _ x (rho_sq ht) 0
    rw [hf'] at hh
    exact hh
  · have hh := hc 0 hp E (remBound t g) (F.positive_tail (rho_sq ht) 0) (remBound_nn _ _)
      (variance ht hg hB (by rw [hf]; exact hd))
    change Fits a L n (diffuse (v-t) E) (fun w x => k * (1+span 0/p) * diffuse (v-t) E w x)
      (decay n * len (remBound t g)) at hh
    rw [he] at hh
    have hu (w x) : rest v t W A w x ≤ heat v (W w) x :=
      sub_le_self _ (heat_nn (sub_nonneg.mpr ht') ((A.slice w).mass_nn) x)
    refine hh.relax (fun w x => ?_) ?_
    · change k * (1+span 0/p) * rest v t W A w x ≤
        k * (rest v t W A w x + ((1+spent 0)/p) * heat v (W w) x)
      rw [show spent 0 = 0 by norm_num [spent],show span 0 = 1 by rfl]
      have h := mul_le_mul_of_nonneg_left (hu w x) (by positivity : 0 ≤ 1 / p)
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hk
      linarith
    · rw [show spent 0 = 0 by norm_num [spent],add_zero,mul_assoc,remBound_len ht]

lemma block_step (hp : 0 < p) (hv : 0 < v) (hk : 0 ≤ k) (hw : Positive W)
    (hg : ∀ x, 0 ≤ g x) (hdom : Dominates W g)
    (hc : Children I R a L n p v k) (hi : span (i+1) ≤ p)
    (h : Block a L n p v k W g i) : Block a L n p v k W g (i+1) := by
  obtain ⟨F,hs,hm,hf⟩ := h
  let t := time p v i
  let A := F.cut (rho t) (limit (i+1))
  let E := F.tail (rho t) (limit (i+1))
  have ht := (time_pos hp hv i).le
  have hr : t+t ≤ v := by
    rw [show t+t = time p v (i+1) from (time_next _ _ _).symm]
    linarith [time_le hp hv hi]
  have hs' (w) : Smooth (A.slice w) t (limit (i+1)) (heat (t+t) (W w)) := by
    rw [← heat_comp]
    exact smooth_cut ht (F.slice w) (hm w)
  have he : Positive E := F.positive_tail (rho_sq ht) _
  have he' (w x) : E w x ≤ loss i * heat (t+t) (W w) x := by
    rw [← heat_comp]
    exact discard ht i (hs w) (heat_nn ht (hw.nn w)) x
  let G := fun x => loss i * heat (t+t) g x
  have hd' : Dominates E G := by
    intro w x
    have hu : heat (t+t) (W w) x ≤ norm2 w * heat (t+t) g x :=
      hdom.later (add_nonneg ht ht) w x
    unfold G
    exact (he' w x).trans ((mul_le_mul_of_nonneg_left hu (loss_pos i).le).trans (by
      rw [mul_left_comm]))
  have hl : len G ≤ loss i * len g := by
    unfold G
    rw [len_mul (loss_pos i).le]
    exact mul_le_mul_of_nonneg_left (len_heat (add_nonneg ht ht) g) (loss_pos _).le
  have heq : rest v (t+t) W A =
      fun w x => rest v t W F w x + heat (v-(t+t)) (E w) x := by
    funext w x
    have hh : E w = fun y => heat t (F.slice w).mass y - (A.slice w).mass y := rfl
    simp only [rest,Split.rest,hh,heat_sub,heat_comp,show t+(v-(t+t)) = v-t by ring]
    ring
  have hd := hc (i+1) hi E G he (fun x => mul_nonneg (loss_pos i).le
    (heat_nn (add_nonneg ht ht) hg x)) hd'
  rw [time_next] at hd
  refine ⟨A,?_,?_,?_⟩
  · rw [time_next,show (time p v i + time p v i)/2 = t by unfold t; ring]
    exact hs'
  · intro w x
    rw [time_next,← heat_comp]
    exact ((F.slice w).mass_cut _ _ (rho_sq ht) _).trans (heat_mono ht (hm w) x)
  · rw [time_next,heq]
    exact (hf.plus hd).relax
      (fun w x => budget_step hp hk i (heat_nn hv.le (hw.nn w) x) (heat_under hr (he' w) x))
      (norm_step i hl)

lemma block (hp : 0 < p) (hv : 0 < v) (hk : 0 ≤ k) (hw : Positive W)
    (hg : ∀ x, 0 ≤ g x) (hd : Dominates W g)
    (hc : Children I R a L n p v k) (hi : span i ≤ p) : Block a L n p v k W g i := by
  induction i with
  | zero => exact block_zero hi hv hk hw hg hd hc
  | succ i ih =>
    exact block_step hp hv hk hw hg hd hc hi (ih ((span_mono (Nat.le_succ i)).trans hi))

end FixedHost.Rank.PSD
