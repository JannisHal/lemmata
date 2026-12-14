module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Omissions

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! One panel and two densities per product, selected simultaneously.
A product whose second density is too large can fall back to its
ordinary support rule. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists
variable {r : ℕ} {γ ν : Bool → ℝ} {d₀ : Bool → ℕ}
  {A : Fin r → Family V} {D : Fin r × Bool → Bank V}

lemma pair_average {ι : Type} [Fintype ι] [Nonempty ι] {f : Bool → ι → ℝ}
    {a : Bool → ℝ} (hp : ∀ i, 0 < a i) (hn : ∀ i x, 0 ≤ f i x)
    (hm : ∀ i, avg (f i) ≤ (r:ℝ)*a i) :
    ∃ x, ∀ i, f i x ≤ (r:ℝ)*(2*a i) := by
  let g := fun x => a true*f false x + a false*f true x
  obtain ⟨x,_,hx⟩ := exists_min_image univ g univ_nonempty
  have hh := avg_mono (f := fun _ => g x) (fun i => hx i (mem_univ _))
  rw [avg_const] at hh
  unfold g at hh
  rw [avg_add,avg_scale,avg_scale] at hh
  have ht := hh.trans (add_le_add
    (mul_le_mul_of_nonneg_left (hm false) (hp _).le)
    (mul_le_mul_of_nonneg_left (hm true) (hp _).le))
  refine ⟨x,?_⟩
  rintro (_|_)
  · apply le_of_mul_le_mul_left _ (hp true)
    linarith [mul_nonneg (hp false).le (hn true x)]
  · apply le_of_mul_le_mul_left _ (hp false)
    linarith [mul_nonneg (hp true).le (hn false x)]

def passing (G : Finset V) (B : Family V) (D : Bank V) := escaped B (G \ D.active)

def mass (p : Panel F W s) (B : Family V) := mean F (p.lift (event B))

lemma mass_nn (p : Panel F W s) (B : Family V) : 0 ≤ mass p B :=
  mean_nn _ (fun _ => by unfold Panel.lift event; split <;> norm_num)

lemma mass_le (p : Panel F W s) {B' : Family V} (hb : B ⊆ B') : mass p B ≤ mass p B' := by
  unfold mass Panel.lift
  rw [event_eq,event_eq]
  exact ber_mono (by norm_num) (by norm_num) (fun _ _ => test_mono (fun h => hb h))

theorem both_panels [Fintype V] (hg : 2*s ≤ G.card) (hγ : ∀ i, 0 ≤ γ i)
    (hv : ∀ i, 0 < ν i) (hs : ∀ i, (d₀ i:ℝ)*γ i+(1/2:ℝ)^(d₀ i) ≤ ν i)
    (h : ∀ j : Fin r × Bool, ∀ x ∈ G, γ j.2 ≤ density G s (omitLabel (A j.1) x) →
          x ∈ (D j).active) :
    ∃ F W, F ∪ W ⊆ G ∧ ∃ p : Panel F W s,
      ∀ i, (∑ j, mass p (passing G (A j) (D (j,i)))) ≤ (r:ℝ)*(2*ν i) := by
  obtain ⟨F,W,hp,⟨p⟩⟩ := panel_exists hg
  let f (i : Bool) (q : ↥(perms G)) (j : Fin r) :=
    mass (p.rename q) (passing G (A j) (D (j,i)))
  have hh (i) (j) : avg (fun q => f i q j) ≤ ν i := by
    unfold f mass
    rw [panel_average p hp,event_eq]
    refine le_trans (few_omissions hg sdiff_subset (hγ i) ?_ (d₀ i)) (hs i)
    intro x hx
    exact le_of_not_ge (fun he => (mem_sdiff.mp hx).2 (h (j,i) x (mem_sdiff.mp hx).1 he))
  have hm (i) : avg (fun q => ∑ j, f i q j) ≤ (r:ℝ)*ν i := by
    rw [avg_sum univ (fun j q => f i q j)]
    refine (sum_le_sum (fun j _ => hh i j)).trans ?_
    rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin]
  obtain ⟨q,hq⟩ := pair_average hv (f := fun i q => ∑ j, f i q j)
    (fun _ _ => sum_nonneg (fun _ _ => mass_nn _ _)) hm
  have hx : push q F ∪ push q W ⊆ G :=
    (push_union q F W).symm.le.trans ((push_mono q hp).trans (push_ground q).le)
  exact ⟨_,_,hx,p.rename q,hq⟩
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
