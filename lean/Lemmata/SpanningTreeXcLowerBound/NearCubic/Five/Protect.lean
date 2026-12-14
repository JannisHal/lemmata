module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Actual

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! The inactive support bound upgrades to a conditional comparison
bound on the actual column. Active exceptions have tight support rows. -/
namespace FiveLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer
open scoped Classical
noncomputable section
variable {V : Type} [DecidableEq V] {G S U C N H F W E : Finset V}
  {d K s m a : ℕ} {B : Finset (Finset V)}

open BranchingMean (supports)
open Lemmata.SpanningTreeMinSplit (subtourSlack)
variable {n s k r q Q K : ℕ} [NeZero k] {F W H S N : Finset (Fin n)}
  {w : Draw (Role k) F} {o : Fin n → Fin k} {p : Panel F W s} {J : Finset (Pos k)}
  {f : Left n r} {v : Right n k r} {j : Fin r} {D : Fin r → Bank (Fin n)}
  {L : Family (Fin n)} {δ ρ ν τ σ u η : ℝ}
open BranchingLists

omit [NeZero k] in
lemma supported (p : Panel F W s) (hf : F ∪ W ⊆ H) (w : Draw (Role k) F)
    (f : Left n r) (j : Fin r) (i : Fin k) (X : Finset (Fin n)) (hx : X ⊆ F) :
    masked (core w) (pattern w {x i}) (present (p.lift (f j))) X ≤
      p.lift (event (omitLabel (supports H s f j) (label w (x i)))) X := by
  have hn : 0 ≤ p.lift (event (omitLabel (supports H s f j) (label w (x i)))) X :=
    BranchingMean.event_nn _ _
  unfold masked
  split
  next he =>
    by_cases hh : 0 < p.lift (f j) X
    · have hu : label w (x i) ∉ p.row X := by
        intro hz
        have hm : label w (x i) ∈ p.row X ∩ core w :=
          mem_inter.mpr ⟨hz,mem_image_of_mem _ (mem_univ (mid (x i)))⟩
        rw [p.on_core hx w,he] at hm
        exact (mem_sdiff.mp (mem_inter.mp hm).1).2 (mem_image_of_mem _ (mem_singleton_self _))
      have hm : p.row X ∈ omitLabel (supports H s f j) (label w (x i)) :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(p.sub hx).trans hf,p.size hx⟩,hh⟩,hu⟩
      rw [present,yes hh]
      exact (ite_eq_left hm).ge
    · rw [present,no hh]
      exact hn
  next => exact hn

lemma protect (z : Products H s f v) (hf : F ∪ W ⊆ H)
    (hr : Ready N p (4*k-3) K δ ρ ν (supports H s f) D)
    (ht : (2:ℝ)^(4*k)*ν ≤ τ) (hw : Function.Injective (value w))
    (hb : 0 < v j (actual W hw o))
    (h : Good W (supports H s f j) (D j) L w o) :
    Protected w (p.lift (f j)) τ L := by
  intro i he
  have hv : label w (x i) ∉ (D j).active := by
    intro ha
    obtain ⟨X,hX,hz⟩ := (h.witness i he ha).zero hw
    obtain ⟨hc,hp⟩ := mem_filter.mp hX
    exact hp.ne' (z.one _ hb (mem_powersetCard.mp hc).1 hz)
  have hd := hr.small j _ (w (mid (x i))).property hv
  rw [gain,BranchingLists.cond,core_size hw]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) ht
  exact (ber_mono (by norm_num) (by norm_num) (supported p hf w f j i)).trans hd

def Prepared (H : Finset (Fin n)) (f : Left n r) (p : Panel F W s) (D : Fin r → Bank (Fin n))
    (τ σ u : ℝ) (w : Draw (Role k) F) (o : Fin n → Fin k) :=
  Selected W (supports H s f) D (fun j => lists n k τ σ u F (p.lift (f j)))
    (fun j => wall n k τ F (p.lift (f j))) (weights k σ u) w o

def localError (H : Finset (Fin n)) (f : Left n r) (p : Panel F W s) (D : Fin r → Bank (Fin n))
    (τ σ u : ℝ) (w : Draw (Role k) F) (o : Fin n → Fin k) (j : Fin r) :=
  debit W (supports H s f j) (D j) (lists n k τ σ u F (p.lift (f j))) w o σ u

lemma localScore (z : Products H s f v) (hf : F ∪ W ⊆ H)
    (hr : Ready N p (4*k-3) K δ ρ ν (supports H s f) D)
    (ht : (2:ℝ)^(4*k)*ν ≤ τ)
    (b : Parameters k F.card K q Q τ σ u η) (hn : 0 < n) (hp : (n:ℝ)^2 ≤ 2^k)
    (c : Prepared H f p D τ σ u w o) (j : Fin r) :
    Score w (v j (actual W c.inj o)) (p.lift (f j))
      (4*n*k*τ + localError H f p D τ σ u w o j / 4) := by
  have he (i) (_ : i ∈ univ) : 0 ≤ localError H f p D τ σ u w o i :=
    debit_nn _ _ _ _ _ _ b.high.pos.le (zero_le_one.trans b.coarse)
  have hs : (∑ i, localError H f p D τ σ u w o i) < 1 := c.cost
  rcases (z.right j (actual W c.inj o)).eq_or_lt with hz | hb
  · rw [← hz]
    have := b.low
    have := he j (mem_univ _)
    exact (zero_score _ _).enlarge (by positivity)
  exact switch_score b hn hp (actual_control z p hf c.inj o hb) c.inj (c.limited j)
    (fun _ => protect z hf hr ht c.inj hb) ((single_le_sum he (mem_univ j)).trans_lt hs)

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
