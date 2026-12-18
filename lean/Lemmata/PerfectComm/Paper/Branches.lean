module

public import Lemmata.PerfectComm.Paper.Draws
public import Lemmata.PerfectComm.Deterministic.Domination

@[expose] public section

/-! The probability that even one unsuccessful branch survives. Unfinished
branches can only be more numerous if a color is allowed to lose neighbors
even when the current vertex is no longer available for that color.
The actual multicoloring always chooses an available color. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Sample
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Colored
open Lemmata.PerfectComm.Multi
variable {α : Type} {V X : Finset α} {G E : SimpleGraph α} {w : α → ℝ}
  {m t r D : ℕ} {p η : ℝ} {d : α → ℕ} {C : Palette α m} {x : α}

/-- An upper envelope of the unfinished-branch event, recursively on the
suffix of the common sequence of draws. -/
def unfinished (G : SimpleGraph α) (w : α → ℝ) (X : Finset α) (d : α → ℕ) (p : ℝ) :
    Palette α m → List α → Prop
  | C, [] => p < Weighted.mass w (shortage d X (trim G w p C))
  | C, x::l =>
    let Y := shortage d X (trim G w p C)
    p < Weighted.mass w Y ∧
      if x ∈ Y then ∃ i ∈ choices G w p C x, unfinished G w X d p (thin G C i x) l
      else unfinished G w X d p C l

private lemma finished (G : SimpleGraph α) (w : α → ℝ) (C : Palette α m)
    (l : List α) (ok : Weighted.mass w (shortage d X (trim G w p C)) ≤ p) :
    ¬ unfinished G w X d p C l := by
  cases l <;> simp [unfinished,not_lt.mpr ok]

private lemma half (nn : NN w) (pp : 0 < p) (le : p ≤ Weighted.mass w V)
    (xy : x ∈ shortage d X (trim G w p C))
    (vol : volume w C ≤ r*p)
    (ih : ∀ (B : Palette α m) (s : ℕ), volume w B ≤ s*p →
      chance w V t (unfinished G w X d p B) ≤ 2^((m+1)*s) * (Weighted.mass w V-p/2)^t) :
    chance w V t (fun l => unfinished G w X d p C (x::l)) ≤
      (2^((m+1)*r) * (Weighted.mass w V-p/2)^t) / 2 := by
  let I := choices G w p C x
  apply (chance_union nn I (fun i => unfinished G w X d p (thin G C i x))
    (fun l h => by rw [unfinished] at h; simpa only [ite_eq_left xy] using h.2) t).trans
  have pos : 0 ≤ Weighted.mass w V - p/2 := by linarith
  cases r with
  | zero =>
    have no : I = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hi
      have lt : p < deg G w (C i) x := (mem_filter.mp hi).2
      simp only [Nat.cast_zero,zero_mul] at vol
      linarith only [pp,lt,vol,thin_volume w G C i x,volume_nn nn (thin G C i x)]
    rw [no,sum_empty]
    positivity
  | succ r =>
    have h (i) (hi : i ∈ I) : chance w V t (unfinished G w X d p (thin G C i x)) ≤
        (2:ℝ)^((m+1)*r) * (Weighted.mass w V-p/2)^t := by
      apply ih
      push_cast at vol
      linarith only [vol,(show p < deg G w (C i) x from (mem_filter.mp hi).2),
        thin_volume w G C i x]
    apply (sum_le_sum h).trans
    have card : (I.card:ℝ) ≤ 2^m := by
      have k : I.card ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin _)
      exact_mod_cast (k.trans (Nat.lt_two_pow_self (n:=m)).le)
    rw [sum_const,nsmul_eq_mul,Nat.mul_succ,pow_add,pow_succ (2:ℝ) m]
    apply (mul_le_mul_of_nonneg_right card (by positivity)).trans_eq
    ring

private lemma tail (nn : NN w) (pp : 0 < p) (le : p ≤ Weighted.mass w V) (xv : X ⊆ V)
    (t : ℕ) (C : Palette α m) (r : ℕ) (budget : volume w C ≤ r*p) :
    chance w V t (unfinished G w X d p C) ≤ 2^((m+1)*r) * (Weighted.mass w V-p/2)^t := by
  induction t generalizing C r with
  | zero =>
    rw [chance,pow_zero,mul_one]
    split
    · exact one_le_pow₀ (by norm_num)
    · positivity
  | succ t ih =>
    let Y := shortage d X (trim G w p C)
    have yv : Y ⊆ V := (filter_subset ..).trans xv
    let Z := (2:ℝ)^((m+1)*r) * (Weighted.mass w V-p/2)^t
    have zn : 0 ≤ Z := by
      have : 0 ≤ Weighted.mass w V - p/2 := by linarith
      unfold Z
      positivity
    by_cases heavy : p < Weighted.mass w Y
    · have point (x) (_ : x ∈ V) :
          w x * chance w V t (fun l => unfinished G w X d p C (x::l)) ≤
          w x * Z - if x ∈ Y then w x * (Z/2) else 0 := by
        by_cases xy : x ∈ Y
        · have h : chance w V t (fun l => unfinished G w X d p C (x::l)) ≤ Z/2 :=
            half nn pp le xy budget ih
          rw [ite_eq_left xy]
          linarith only [mul_le_mul_of_nonneg_left h (nn x)]
        · rw [ite_eq_right xy,sub_zero]
          apply mul_le_mul_of_nonneg_left _ (nn x)
          apply le_trans _ (ih _ _ budget)
          exact chance_mono nn (fun l h => by
            rw [unfinished] at h
            simpa only [ite_eq_right (show x ∉ shortage d X (trim G w p C) from xy)] using h.2) t
      have filt : (V.filter fun x => x ∈ Y) = Y := by
        ext x
        simp only [mem_filter,and_iff_right_iff_imp]
        exact fun h => yv h
      rw [chance]
      apply (sum_le_sum point).trans
      rw [sum_sub_distrib,← sum_filter,filt,← sum_mul,← sum_mul,pow_succ,
        ← mul_assoc ((2:ℝ)^((m+1)*r))]
      change Weighted.mass w V * Z - Weighted.mass w Y * (Z / 2) ≤ Z * (Weighted.mass w V - p/2)
      linarith only [mul_le_mul_of_nonneg_right heavy.le zn]
    · have eq : unfinished G w X d p C = fun _ => False := by
        funext l
        exact propext (iff_false_intro (finished _ _ _ _ (le_of_not_gt heavy)))
      have nil (s : ℕ) : chance w V s (fun _ => False) = 0 := by
        induction s with
        | zero => simp [chance]
        | succ s hi => simp [chance,hi]
      rw [eq,nil]
      have : 0 ≤ Weighted.mass w V - p/2 := by linarith
      positivity

/-- At most one quarter of all sequences admit any unfinished branch. -/
theorem unfinished_probability (nn : NN w) (pw : 0 < Weighted.mass w V) (xv : X ⊆ V)
    (pd : 1 ≤ D) (eq : Weighted.mass w V = D*p) (m : ℕ) (G : SimpleGraph α) (d : α → ℕ) :
    chance w V (trials m D) (unfinished G w X d p (fun _ : Fin m => X)) ≤
      1/4 * Weighted.mass w V ^ trials m D := by
  have hd : 1 ≤ (D:ℝ) := by exact_mod_cast pd
  have dp : 0 < (D:ℝ) := by linarith
  have pp := pos_of_mul_pos_right (eq ▸ pw : 0 < (D:ℝ)*p) dp.le
  have le : p ≤ Weighted.mass w V := by nlinarith
  have budget : volume w (fun _ : Fin m => X) ≤ (↑(m*D):ℝ)*p := by
    rw [volume,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,mul_assoc,← eq]
    exact mul_le_mul_of_nonneg_left (nn.mono xv) (by positivity)
  apply (tail nn pp le xv _ _ _ budget).trans
  let a := (m+1)*(m*D)
  have sm : (1-1/(2*(D:ℝ)))^(trials m D) ≤ 1 / 2^(a+2) := by
    apply StabGen.shrink_pow
    · rw [div_le_iff₀ (by positivity)]; linarith
    · change (↑(a+2):ℝ) ≤ (↑(4*D*(a+1)):ℝ) * _
      push_cast
      field_simp
      linarith only [Nat.cast_nonneg (α:=ℝ) a]
  have rewrite : Weighted.mass w V - p/2 = (1-1/(2*(D:ℝ))) * Weighted.mass w V := by
    rw [eq]
    field_simp
  rw [rewrite,mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (mul_le_mul_of_nonneg_left sm (by positivity : 0 ≤ (2:ℝ)^a)).trans_eq
  rw [pow_add]
  field_simp
  ring

end Lemmata.PerfectComm.Paper.Sample
