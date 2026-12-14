module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Ceiling

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Cost of a missed request at a successful string. Retain the fraction
of fixed coordinates even on subcubes of small density. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

def lockTail (K d : ℕ) := ((K:ℝ)+1)*(1/2:ℝ)^K / d

lemma scaled_half {K b : ℕ} (hk : K ≤ b) :
    (b:ℝ)*(1/2:ℝ)^b ≤ ((K:ℝ)+1)*(1/2:ℝ)^K := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hp : (u:ℝ)+1 ≤ (2:ℝ)^u := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := u))
  rw [pow_add,← mul_assoc,mul_right_comm, one_div,inv_pow]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  push_cast
  nlinarith [show 0 ≤ (K:ℝ)*u by positivity]

lemma lock_failure (hd : 0 < d) (K : ℕ) (A : Bits d → Prop) (miss : Bits d → Fin d → Prop)
    (h : ∀ X i, A X → miss X i → ∀ Y, A Y → (i ∈ X ↔ i ∈ Y)) :
    avg (fun X => avg (fun i => test (A X ∧ miss X i))) ≤
      avg (fun X => test (A X)) * (K/(d:ℝ)) + lockTail K d := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hn := avg_nn (fun X => test_nn (A X))
  have hh (X) :
      avg (fun i => test (A X ∧ miss X i)) ≤ test (A X) * ((locks A).card/(d:ℝ)) := by
    by_cases hx : A X
    · rw [yes hx,one_mul,avg_test,Fintype.card_fin]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Nat.cast_le.mpr
      apply card_le_card
      intro i hi
      have hi' := (mem_filter.mp hi).2.2
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      intro Y Z hy hz
      exact (h X i hx hi' Y hy).symm.trans (h X i hx hi' Z hz)
    · simp only [hx,false_and,no (not_false : ¬False),avg_const,zero_mul,le_refl]
  refine (avg_mono hh).trans ?_
  rw [avg_post]
  rcases le_total K (locks A).card with hk|hk
  · refine le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hn (by positivity)))
    have hl := small_cube A (le_refl _)
    rw [lockTail,← mul_div_assoc,mul_comm _ ((locks A).card:ℝ)]
    exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hl (by positivity)).trans
      (scaled_half hk)) (by positivity)
  · refine le_trans ?_ (le_add_of_nonneg_right (by unfold lockTail; positivity))
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by exact_mod_cast hk)
      (by positivity)) hn

variable [Fintype V]
omit [Fintype V] in
lemma precise_cube (b : Board G S U C d) (i₀ : Fin d) (K : ℕ)
    (B : Finset (Finset V)) (q : ↥(perms G)) :
    avg (fun X => avg (fun i => loss B (push (q*b.move X i) S)
      (push (q*b.move X i) U) (push (q*b.move X i) C))) ≤
    avg (fun X => avg (fun i => test (push (q*b.move X i) S ∈ B))) *
      (K/(d:ℝ)) + lockTail K d := by
  let _ : Nonempty (Fin d) := ⟨i₀⟩
  let A := fun X => push (q*b.move X i₀) S ∈ B
  let fail := fun X i => Miss B (push (q*b.move X i) U) (push (q*b.move X i) C)
  have he (X) (i) : push (q*b.move X i) S = push (q*b.move X i₀) S := by
    rw [push_mul,push_mul,b.move_row X i i₀]
  have h := lock_failure (d := d) (by have := i₀.isLt; omega) K A fail (by
    intro X i _ hm Y hy
    by_contra hn
    exact b.other q hn (by rw [he]; exact hy) hm)
  simp only [loss,he,avg_const]
  exact h

theorem precise_orbit (b : Board G S U C d) (hd : 0 < d) (K : ℕ)
    (B : Finset (Finset V)) :
    avg (fun p : ↥(perms G) => loss B (push p S) (push p U) (push p C)) ≤
    avg (fun p : ↥(perms G) => test (push p S ∈ B)) * (K/(d:ℝ)) + lockTail K d := by
  let _ : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have h := avg_mono (fun q => precise_cube b ⟨0,hd⟩ K B q)
  rw [avg_add,avg_post,avg_const,
    avg_flip (fun p => loss B (push p S) (push p U) (push p C)) b.move,
    avg_flip (fun p => test (push p S ∈ B)) b.move] at h
  exact h

lemma precise_shadow (hd : 0 < d) (hs : d*a+a ≤ s)
    (hm : s+d*a+a ≤ m) (hg : m ≤ G.card) (B : Finset (Finset V)) (K : ℕ) :
    layer G m (fun U => density U s B * riskAt G a B U) ≤
      density G s B * (K/(d:ℝ)) + lockTail K d := by
  have ha : a ≤ G.card := by omega
  have hsm : s ≤ m := by omega
  have h : triple G s m a (fun S U C =>
      avg (fun p : ↥(perms G) => loss B (push p S) (push p U) (push p C))) ≤
      triple G s m a (fun S _ _ =>
        avg (fun p : ↥(perms G) => test (push p S ∈ B)) * (K/(d:ℝ)) + lockTail K d) := by
    apply triple_mono
    intro U hu S hS C hc
    obtain ⟨hU,huc⟩ := mem_powersetCard.mp hu
    obtain ⟨hsub,hsc⟩ := mem_powersetCard.mp hS
    obtain ⟨hcg,hac⟩ := mem_powersetCard.mp hc
    have hh := card_union_le S C
    obtain ⟨b⟩ := board_exists (d := d) (le_trans (by rw [hac]; omega) (le_card_sdiff C S))
      (le_trans (by rw [hac]; omega) (le_card_sdiff (S ∪ C) U)) hsub hU hcg
    exact precise_orbit b hd K B
  have eq : triple G s m a (fun S _ _ => avg (fun p : ↥(perms G) =>
      test (push p S ∈ B)) * (K/(d:ℝ)) + lockTail K d) =
      density G s B * (K/(d:ℝ)) + lockTail K d := by
    have he := triple_avg G s m a (fun S _ _ => test (S ∈ B) * (K/(d:ℝ)) + lockTail K d)
    simp only [avg_add,avg_post,avg_const] at he
    rw [he]
    simp only [triple,layer_const ha]
    rw [common_mean hsm hg,layer_add,layer_post,layer_const (hsm.trans hg)]
    rfl
  rw [eq,triple_avg G s m a (loss B)] at h
  unfold triple loss at h
  simp only [test_both,layer_scale,layer_post] at h
  exact h

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
