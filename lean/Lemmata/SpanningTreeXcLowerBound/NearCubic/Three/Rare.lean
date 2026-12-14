module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Spectrum

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! A uniform bound for tiny starting means, with no factor exponential
in the number of positions. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists BranchingMoment
variable {R : Type} [Fintype R] [DecidableEq R] {q : ℕ} {τ ε : ℝ}
  {I D Y : Finset V} {f : Finset V → ℝ}

def starts (F : Finset V) := (range 4).biUnion (fun a => F.powersetCard a)
def quiet (F I : Finset V) (τ ε : ℝ) (f : Finset V → ℝ) :=
  ∀ D ∈ starts F, ∀ Y ∈ D.powerset, mean F (masked D Y f) ≤ τ →
    spectrum F I (masked D Y f) ≤ ε

lemma in_starts : D ∈ starts F ↔ D ⊆ F ∧ D.card ≤ 3 := by
  simp only [starts,mem_biUnion,mem_range,mem_powersetCard]
  constructor
  · rintro ⟨a,ha,hs,hc⟩
    exact ⟨hs,by omega⟩
  · exact fun ⟨hs,hc⟩ => ⟨_,by omega,hs,rfl⟩

lemma quiet.bound (h : quiet F I τ ε f) (hs : D ⊆ F) (hc : D.card ≤ 3)
    (hμ : mean F (masked D Y f) ≤ τ) :
    BranchingLists.cond F I Y (masked D Y f) ≤ ε := by
  have he : masked D (Y ∩ D) f = masked D Y f := by funext X; simp [masked,inter_assoc]
  refine (below_spectrum _ _ _ _).trans ?_
  have hh := h D (in_starts.mpr ⟨hs,hc⟩) (Y ∩ D) (mem_powerset.mpr inter_subset_right)
  rw [he] at hh
  exact hh hμ

lemma quiet.small (h : quiet F I τ ε f) (hs : D ⊆ I) (hi : I ⊆ F) (hc : D.card ≤ 3)
    (hμ : mean F (masked D Y f) ≤ τ) :
    BranchingLists.cond F I Y f ≤ ε := by
  have he : masked I Y (masked D Y f) = masked I Y f := by
    funext X
    by_cases hh : X ∩ I = Y ∩ I
    · have h' : X ∩ D = Y ∩ D := by
        simpa only [inter_assoc,inter_eq_right.mpr hs] using congrArg (fun T => T ∩ D) hh
      simp [masked,hh,h']
    simp [masked,hh]
  have ht := h.bound (hs.trans hi) hc hμ
  simpa only [BranchingLists.cond,he] using ht

lemma quiet.global (h : quiet F I τ ε f) (hi : I ⊆ F) (hμ : mean F f ≤ τ)
    (Y : Finset V) : BranchingLists.cond F I Y f ≤ ε := by
  have he : masked ∅ Y f = f := by funext X; simp [masked]
  exact h.small (empty_subset _) hi (by simp) (by rwa [he])

lemma starts_size (F : Finset V) : (starts F).card ≤ 4*(F.card+1)^3 := by
  refine card_biUnion_le.trans (le_trans (sum_le_sum (g := fun _ => (F.card+1)^3) ?_)
    (by simp [sum_const,card_range]))
  intro d hd
  rw [card_powersetCard]
  refine (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans ?_)
  exact Nat.pow_le_pow_right (by omega) (by have := mem_range.mp hd; omega)

variable [Nonempty ↥F]

lemma quiet_chance (S : Finset R) (hq : 0 < q) (hs : 2*(S.card:ℝ)^2 ≤ F.card*base q)
    (hτ : (1/4:ℝ)^q ≤ τ) (he : 0 < ε) (hf : ∀ X, 0 ≤ f X) (hc : ∀ X, f X ≤ 1) :
    avg (fun w : Draw R F => test (¬quiet F (block S w) τ ε f)) ≤
      4*(F.card+1:ℝ)^3 * (8*(9*τ/ε)) := by
  let exc := fun (D Y : Finset V) (w : Draw R F) =>
    mean F (masked D Y f) ≤ τ ∧ ε < spectrum F (block S w) (masked D Y f)
  have htau := lt_of_lt_of_le (by positivity) hτ
  have h₁ (D Y) : avg (fun w => test (exc D Y w)) ≤ 9*τ/ε := by
    by_cases hm : mean F (masked D Y f) ≤ τ
    · rw [le_div_iff₀ he,← avg_post]
      refine le_trans (avg_mono ?_) (small_spectrum S hq hs hτ (masked_nn D Y hf) (masked_le D Y hc) hm)
      intro w
      by_cases hx : exc D Y w
      · rw [yes hx,one_mul]; exact hx.2.le
      rw [no hx,zero_mul]
      exact spectrum_nn _ _ _
    · simp only [exc,hm,false_and,no (not_false : ¬False),avg_const]
      positivity
  let bad := fun (D : Finset V) w => ∃ Y ∈ D.powerset, exc D Y w
  have h₂ (D) (hd : D ∈ starts F) : avg (fun w => test (bad D w)) ≤ 8*(9*τ/ε) := by
    refine (avg_union (U := fun Y w => test (exc D Y w)) (S := D.powerset)
      (fun _ _ _ => test_nn _) (fun w ⟨Y,hy,h⟩ => ⟨_,hy,(yes h).ge⟩)).trans ?_
    refine (sum_le_sum (fun Y _ => h₁ D Y)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_powerset]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (show 2^D.card ≤ 2^3 from Nat.pow_le_pow_right (by decide) (in_starts.mp hd).2)
  refine (avg_union (U := fun D w => test (bad D w)) (S := starts F)
    (fun _ _ _ => test_nn _) ?_).trans ?_
  · intro w hx
    unfold quiet at hx
    push Not at hx
    obtain ⟨D,hd,Y,hy,hm,he⟩ := hx
    exact ⟨D,hd,(yes (show bad D w from ⟨Y,hy,hm,he⟩)).ge⟩
  refine (sum_le_sum h₂).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast starts_size F) (by positivity)
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
