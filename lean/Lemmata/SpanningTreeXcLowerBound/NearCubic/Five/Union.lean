module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.SumSquares

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The same start and assignment can be inspected at every scale. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingLists BranchingMoment
variable {q t : ℕ} {f : ℕ → Finset V → ℝ} {σ u : ℝ} {D J : Finset V}

def collect (m : ℕ) (l : ℕ → Family V) :=
  (range (m+1)).biUnion l

lemma mem_collect {l : ℕ → Family V} :
    J ∈ collect m l ↔ ∃ t ≤ m, J ∈ l t := by
  simp [collect]

lemma into_collect (l : ℕ → Family V) (h : t ≤ m) : l t ⊆ collect m l :=
  fun _ h' => mem_collect.mpr ⟨_,h,h'⟩

def threshold (d : ℕ) (σ : ℝ) := (2:ℝ)^d * σ

def jump (q : ℕ) (u : ℝ) := (2000*u)^2 * (16 * (q:ℝ)^2)

def increments (G D : Finset V) (f : ℕ → Finset V → ℝ) (m : ℕ) (σ u : ℝ) :=
  collect m fun t => if σ < mean G (f t) then sig G D (f t) 1 u else ∅

lemma of_increment (h : J ∈ increments G D f m σ u) :
    J ⊆ G \ D ∧ ∃ t ≤ m, σ < mean G (f t) ∧
          mean G (f t) < 1000*u*|fourier G (f t) J| := by
  obtain ⟨t,ht,hj⟩ := mem_collect.mp h
  split at hj
  next hp =>
    obtain ⟨hs,_,hm⟩ := mem_filter.mp hj
    exact ⟨mem_powerset.mp hs,t,ht,hp,by simpa using hm⟩
  next => simp at hj

lemma Chain.jump_bound (h : Chain f) (p : Floors q m σ)
    (G D : Finset V) (hu : 0 ≤ u) :
    bill (increments G D f m σ u) (base q) ≤ jump q u := by
  have hp := base_pos p.order
  have hsub : increments G D f m σ u ⊆ G.powerset :=
    fun _ hj => mem_powerset.mpr ((of_increment hj).1.trans sdiff_subset)
  have hi (J) (hj : J ∈ increments G D f m σ u) :
      (base q)^J.card ≤ (2000*u)^2 * ((base q)^J.card * (variation f G σ m J)^2) := by
    obtain ⟨_,t,ht,hm,hbig⟩ := of_increment hj
    have hn := h.var_nn G p.pos m J
    have he := hbig.trans_le (mul_le_mul_of_nonneg_left (h.dom G p.pos ht J) (by positivity))
    have hle : 1 ≤ 2000*u*variation f G σ m J := by
      apply le_of_mul_le_mul_left _ (p.pos.trans hm)
      linarith [mul_le_mul_of_nonneg_right hm.le
        (show 0 ≤ u*variation f G σ m J by positivity)]
    have hs := pow_le_pow_left₀ zero_le_one hle 2
    rw [one_pow,mul_pow] at hs
    linarith [mul_le_mul_of_nonneg_left hs (pow_nonneg hp.le J.card)]
  refine (sum_le_sum hi).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left
    ((sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans
      (h.mass_var G p)) (sq_nonneg _)

lemma Chain.extend_bound (h : Chain f) (p : Floors q m σ)
    (G D : Finset V) (hu : 0 ≤ u) (d : ℕ) :
    bill (collect m fun t => extend G D (f t) d (threshold d σ) 1 u) (base q)
      ≤ (base q)^D.card * jump q u := by
  have hp := base_pos p.order
  refine (bill_mono hp.le ?_).trans
    ((bill_add (D := D) (increments G D f m σ u) hp.le ?_).trans
      (mul_le_mul_of_nonneg_left (h.jump_bound p _ _ hu) (by positivity)))
  · intro X hx
    obtain ⟨t,ht,he⟩ := mem_collect.mp hx
    rw [extend] at he
    split at he
    next hm =>
      have ht' := lt_of_mul_lt_mul_left hm (by positivity : 0 ≤ (2:ℝ)^d)
      obtain ⟨J,hj,hx⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨J,mem_collect.mpr ⟨t,ht,by rwa [ite_eq_left ht']⟩,hx⟩
    next => simp at he
  · exact fun _ hj => (subset_sdiff.mp (of_increment hj).1).2.symm

lemma Chain.kids_bound (h : Chain f) (p : Floors q m σ)
    (G : Finset V) (hd : D.card ≤ 3) (hu : 0 ≤ u) (d : ℕ) :
    bill (collect m fun t => kids G (f t) d (threshold d σ) 1 u D) (base q)
      ≤ (base q)^D.card * (8*jump q u) := by
  have hp := base_pos p.order
  let l := fun Y => collect m fun t => extend G D (masked D Y (f t)) d (threshold d σ) 1 u
  have hsub : (collect m fun t => kids G (f t) d (threshold d σ) 1 u D)
      ⊆ D.powerset.biUnion l := by
    intro X hx
    obtain ⟨t,ht,he⟩ := mem_collect.mp hx
    obtain ⟨Y,hy,hm⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨Y,hy,mem_collect.mpr ⟨t,ht,hm⟩⟩
  refine (bill_mono hp.le hsub).trans ((bill_bi _ _ hp.le).trans ?_)
  refine (sum_le_sum fun Y _ => (h.mask D Y).extend_bound p G D hu d).trans ?_
  rw [sum_const,nsmul_eq_mul,card_powerset,mul_left_comm]
  have h8 : ((2^D.card:ℕ):ℝ) ≤ 8 := by
    exact_mod_cast (show (2:ℕ)^D.card ≤ 2^3 from pow_le_pow_right₀ (by decide) hd)
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right h8 (by unfold jump; positivity)) (by positivity)

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
