module

public import Lemmata.PerfectComm.Paper.Multicolor
public import Lemmata.PerfectComm.Deterministic.Anchors

@[expose] public section

/-! Probability estimates for independent draws from all of V.
The expressions here are scaled by the total mass to the number of draws. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Sample
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Colored
variable {α : Type} {V X S : Finset α} {E : SimpleGraph α} {w : α → ℝ}
  {t M : ℕ} {η : ℝ} {P Q : List α → Prop}

def chance (w : α → ℝ) (V : Finset α) : ℕ → (List α → Prop) → ℝ
  | 0, P => if P [] then 1 else 0
  | t+1, P => ∑ x ∈ V, w x * chance w V t (fun l => P (x::l))

lemma chance_pos (nn : NN w) (V : Finset α) (t : ℕ) (P : List α → Prop) :
    0 ≤ chance w V t P := by
  induction t generalizing P with
  | zero => rw [chance]; split <;> norm_num
  | succ t ih => rw [chance]; exact sum_nonneg fun x _ => mul_nonneg (nn x) (ih _)

lemma chance_exists (h : 0 < chance w V t P) (nn : NN w) :
    ∃ l, l.length = t ∧ (∀ x ∈ l, x ∈ V) ∧ P l := by
  induction t generalizing P with
  | zero =>
    rw [chance] at h
    exact ⟨[],rfl,by simp,of_not_not fun no => by simp [no] at h⟩
  | succ t ih =>
    rw [chance] at h
    obtain ⟨x,hx,p⟩ : ∃ x ∈ V, 0 < w x * chance w V t (fun l => P (x::l)) := by
      by_contra! no
      exact h.not_ge (sum_nonpos no)
    obtain ⟨l,len,sub,ok⟩ := ih (pos_of_mul_pos_right p (nn x))
    exact ⟨x::l,by simp [len],by simpa using And.intro hx sub,ok⟩

lemma chance_union {β : Type} (nn : NN w) (I : Finset β) (R : β → List α → Prop)
    (sub : ∀ l, P l → ∃ i ∈ I, R i l) (t : ℕ) :
    chance w V t P ≤ ∑ i ∈ I, chance w V t (R i) := by
  induction t generalizing P R with
  | zero =>
    by_cases h : P []
    · obtain ⟨i,hi,ok⟩ := sub [] h
      apply le_trans _ (single_le_sum (f:=fun i => chance w V 0 (R i))
        (fun _ _ => chance_pos nn _ _ _) hi)
      simp [chance,h,ok]
    · rw [chance,ite_eq_right h]
      exact sum_nonneg fun _ _ => chance_pos nn _ _ _
  | succ t ih =>
    simp only [chance]
    rw [sum_comm (s:=I)]
    apply sum_le_sum
    intro x _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (ih _ (fun l => sub (x::l))) (nn x)

lemma chance_mono (nn : NN w) (sub : ∀ l, P l → Q l) (t : ℕ) :
    chance w V t P ≤ chance w V t Q := by
  simpa only [sum_singleton] using chance_union (V:=V) (P:=P) nn {()} (fun _ => Q)
    (fun l h => ⟨(),mem_singleton_self _,sub l h⟩) t

lemma difference (nn : NN w) (V : Finset α) (t : ℕ) (P Q : List α → Prop) :
    chance w V t P - chance w V t Q ≤ chance w V t (fun l => P l ∧ ¬ Q l) := by
  induction t generalizing P Q with
  | zero => by_cases hp : P [] <;> by_cases hq : Q [] <;> norm_num [chance,hp,hq]
  | succ t ih =>
    simp only [chance,← sum_sub_distrib]
    apply sum_le_sum
    intro x _
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_left (ih _ _) (nn x)

theorem chance_draws (w : α → ℝ) (V : Finset α) (A : Finset α → Prop) (t : ℕ) (S : Finset α) :
    chance w V t (fun l => A (l.toFinset ∪ S)) = draws w V A t S := by
  induction t generalizing S with
  | zero => simp [chance,draws]
  | succ t ih =>
    simp only [chance,draws,List.toFinset_cons]
    apply sum_congr rfl
    intro x _
    rw [← ih]
    simp only [union_insert,insert_union]

private theorem clear_insert {x : α} (clear : ClearOn E X S)
    (hx : x ∉ shadow E X (S ∩ X)) : ClearOn E X (insert x S) := by
  intro u hu v hv ne uv
  obtain ⟨h₁,uX⟩ := mem_inter.mp hu
  obtain ⟨h₂,vX⟩ := mem_inter.mp hv
  rcases mem_insert.mp h₁ with rfl | us <;> rcases mem_insert.mp h₂ with rfl | vs
  · exact ne rfl
  · exact hx (mem_shadow.mpr ⟨uX,v,mem_inter.mpr ⟨vs,vX⟩,uv.symm⟩)
  · exact hx (mem_shadow.mpr ⟨vX,u,mem_inter.mpr ⟨us,uX⟩,uv⟩)
  · exact clear (mem_inter.mpr ⟨us,uX⟩) (mem_inter.mpr ⟨vs,vX⟩) ne uv

/-- At each step the forbidden mass is at most Mη. This includes the case
of vertices of weight zero and does not condition draws on X. -/
theorem clear_draws (nn : NN w) (pe : 0 ≤ η) (marks : Sparse E w X η)
    (cap : (M:ℝ)*η ≤ Weighted.mass w V) :
    (Weighted.mass w V - M*η)^M ≤ draws w V (ClearOn E X) M ∅ := by
  apply draws_lower (M:=M) (ok:=ClearOn E X) nn (sub_nonneg.mpr cap)
    (fun _ => id) _ (by simp [ClearOn]) (by simp)
  intro S sm clear
  let B := shadow E X (S ∩ X)
  have sz : (S ∩ X).card ≤ M := (card_le_card inter_subset_left).trans sm.le
  have b : Weighted.mass w B ≤ M*η :=
    (StabGen.mass_shadow nn (D:=S ∩ X) fun v hv => marks v (mem_inter.mp hv).2).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast sz) pe)
  exact ⟨V \ B,sdiff_subset,by linarith only [nn.diff V B,b],
    fun _ hx => clear_insert clear (mem_sdiff.mp hx).2⟩

private lemma bernoulli {z : ℝ} (p : 0 ≤ z) (u : z ≤ 1) (n : ℕ) :
    1 - n*z ≤ (1-z)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    push_cast
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr u))
    linarith only [show 0 ≤ (n:ℝ)*z*z by positivity]

/-- At least three quarters of all samples have no marked edge. -/
theorem clear_probability (nn : NN w) (pw : 0 < Weighted.mass w V)
    (pe : 0 ≤ η) (marks : Sparse E w X η) (size : (M:ℝ)^2*η ≤ Weighted.mass w V/4) :
    3/4 * Weighted.mass w V^M ≤ chance w V M (fun l => ClearOn E X l.toFinset) := by
  have cap : (M:ℝ)*η ≤ Weighted.mass w V := by
    by_cases z : M = 0
    · simpa [z] using pw.le
    have big : 1 ≤ (M:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
    have mul := mul_le_mul_of_nonneg_right (show (M:ℝ) ≤ (M:ℝ)^2 by nlinarith) pe
    linarith
  have eq := chance_draws w V (ClearOn E X) M ∅
  simp only [union_empty] at eq
  rw [eq]
  apply le_trans _ (clear_draws nn pe marks cap)
  let z := (M:ℝ)*η/Weighted.mass w V
  have sz : (M:ℝ)*z ≤ 1/4 := by
    unfold z
    rw [← mul_div_assoc,div_le_iff₀ pw]
    linarith only [size]
  have low := bernoulli (show 0 ≤ z by unfold z; positivity)
    (show z ≤ 1 from (div_le_one pw).mpr cap) M
  have eq' : Weighted.mass w V - (M:ℝ)*η = (1-z) * Weighted.mass w V := by unfold z; field_simp
  rw [eq',mul_pow]
  exact mul_le_mul_of_nonneg_right (by linarith only [low,sz]) (by positivity)

end Lemmata.PerfectComm.Paper.Sample
