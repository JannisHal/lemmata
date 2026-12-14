module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Panel

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Preselection of the signal labels, filling map and two sets of rules.
The label bound covers both possibilities simultaneously. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

variable {r : ℕ} {γ ρ ν : Bool → ℝ} {b : Bool → ℕ} {δ τ σ ξ : ℝ}
  {A : Fin r → Family V} {D : Fin r × Bool → Bank V}
  {p : Panel F W s} {hi : Fin r → Bool}

structure Stock (N : Finset V) (p : Panel F W s) (a K : ℕ) (ρ : Bool → ℝ)
    (δ τ σ ξ : ℝ) (A : Fin r → Family V) (D : Fin r × Bool → Bank V)
    (hi : Fin r → Bool) : Prop where
  valid : ∀ j, Valid (D j) N (F ∪ W) s a K (ρ j.2) (A j.1)
  limit : ∀ z ∈ F ∪ W, (∑ j, load N K (D j) z) ≤ δ
  low : ∀ j x, x ∈ F → x ∉ (D (j,false)).active → mass p (omitLabel (A j) x) ≤ τ
  high : ∀ j x, x ∈ F → x ∉ (D (j,hi j)).active → mass p (omitLabel (A j) x) ≤ σ
  rare : (∑ j, test (hi j = false)) ≤ (r:ℝ)*ξ

lemma pick_rules (hf : F ∪ W ⊆ G) (hs : 0 < σ) (ht : τ ≤ σ)
    (hl : (r:ℝ)*(2*ν false) ≤ τ) (hh : 2*ν true ≤ ξ*σ)
    (hv : ∀ j, Valid (D j) N G s a K (ρ j.2) (A j.1))
    (hc : ∀ z ∈ G, (∑ j, load N K (D j) z) ≤ δ)
    (hm : ∀ i, (∑ j, mass p (passing G (A j) (D (j,i)))) ≤ (r:ℝ)*(2*ν i)) :
    ∃ hi, Stock N p a K ρ δ τ σ ξ A D hi := by
  let f := fun j i => mass p (passing G (A j) (D (j,i)))
  let pick := fun j => decide (f j true ≤ σ)
  have he j x i (hx : x ∈ F) (hn : x ∉ (D (j,i)).active) :
      mass p (omitLabel (A j) x) ≤ f j i :=
    mass_le _ (escaped_covers (mem_sdiff.mpr ⟨hf (mem_union_left _ hx),hn⟩))
  have hlo j x (hx : x ∈ F) (hn : x ∉ (D (j,false)).active) :
      mass p (omitLabel (A j) x) ≤ τ :=
    (he j x false hx hn).trans ((single_le_sum (f := fun y => f y false)
      (fun _ _ => mass_nn _ _) (mem_univ j)).trans ((hm false).trans hl))
  refine ⟨pick,fun j => (hv j).shrink hf,fun z hz => hc z (hf hz),hlo,?_,?_⟩
  · intro j x hx hn
    by_cases ht' : f j true ≤ σ
    · rw [show pick j = true by simp [pick,ht']] at hn
      exact (he j x true hx hn).trans ht'
    rw [show pick j = false by simp [pick,ht']] at hn
    exact (hlo j x hx hn).trans ht
  · have hstep j (_ : j ∈ univ) : test (pick j = false)*σ ≤ f j true := by
      by_cases h : f j true ≤ σ
      · simpa [pick,h,test] using (show 0 ≤ f j true from mass_nn _ _)
      simpa [pick,h,test] using (le_of_not_ge h)
    apply le_of_mul_le_mul_right _ hs
    rw [sum_mul,mul_assoc]
    exact (sum_le_sum hstep).trans ((hm true).trans
      (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)))

structure Support (n h r s a d K : ℕ) (b : Bool → ℕ) (γ ρ ν : Bool → ℝ)
    (δ τ σ ξ : ℝ) : Prop where
  lo : 2*s ≤ h
  up : h ≤ 3*s
  budget : (r:ℝ)*2*(2*(K:ℝ)^2) ≤ ((h-2*s:ℕ):ℝ)*δ
  pos : 0 < δ
  sp : 0 < s
  dp : 0 < d
  room : 2*(d*(4*a)+(4*a)) ≤ s
  gp : ∀ i, 0 < γ i
  rp : ∀ i, 0 < ρ i
  price : ∀ i, b i/(d:ℝ) ≤ ρ i/16
  short : ∀ i, lockTail (b i) d ≤ γ i*ρ i/16
  tail : ∀ i, (n+1:ℝ)*(1/2)^K ≤ γ i*ρ i/16
  signal : ∀ i, 0 < ν i
  hit : ∀ i, (b i:ℝ)*γ i+(1/2:ℝ)^(b i) ≤ ν i
  small : 0 < σ
  fit : τ ≤ σ
  ordinary : (r:ℝ)*(2*ν false) ≤ τ
  unusual : 2*ν true ≤ ξ*σ

theorem build_stock [Fintype V] (h : Support N.card H.card r s a d K b γ ρ ν δ τ σ ξ)
    (hn : H ⊆ N) (A : Fin r → Family V) :
    ∃ F W, F ∪ W ⊆ H ∧ ∃ (p : Panel F W s) (D : Fin r × Bool → Bank V)
      (hi : Fin r → Bool), Stock N p a K ρ δ τ σ ξ A D hi := by
  let A' (j : Fin r × Bool) := A j.1
  let ρ' (j : Fin r × Bool) := ρ j.2
  let γ' (j : Fin r × Bool) := γ j.2
  have hsup : ∀ G ⊆ H, 2*s ≤ G.card → ∀ j : Fin r × Bool, ∀ z ∈ G,
      γ' j ≤ density G s (omitLabel (A' j) z) →
      ∃ D, Stored N G s a K (ρ' j) (omitLabel (A' j) z) D := by
    intro G hg hc j z _ hm
    have hr := h.room
    have ha : Repair N G s (4*a) d (b j.2) K (γ' j) (ρ' j) :=
      ⟨hg.trans hn,h.dp,h.sp,by omega,by omega,h.gp _,h.rp _,h.price _,h.short _,h.tail _⟩
    obtain ⟨D,hd,he⟩ := improved ha hm
    exact ⟨D,hd,G,Subset.refl _,(card_le_card hg).trans h.up,he.trans (half_le_self (h.rp _).le)⟩
  have hb : (Fintype.card (Fin r × Bool):ℝ)*(2*(K:ℝ)^2) ≤ ((H.card-2*s:ℕ):ℝ)*δ := by
    simpa using h.budget
  obtain ⟨D,hw,hg,hs⟩ := prune h.pos h.lo hb hsup
  have hc : surplus N H K δ D ⊆ H := filter_subset _ _
  obtain ⟨F,W,hF,p,hp⟩ := both_panels (D := D) (A := A) hg (fun i => (h.gp i).le)
    h.signal h.hit hs
  obtain ⟨hi,hhi⟩ := pick_rules hF h.small h.fit h.ordinary h.unusual
    (D := D) (A := A) (ρ := ρ) (fun j => hw j)
    (fun _ hz => (mem_filter.mp hz).2) hp
  exact ⟨F,W,hF.trans hc,p,D,hi,hhi⟩
end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
