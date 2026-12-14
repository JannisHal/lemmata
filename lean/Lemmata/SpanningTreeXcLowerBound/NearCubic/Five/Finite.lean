module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Five.Protect

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Finite theorem for all label sets under explicit inequalities.
The numerical gap is exactly one, without a binomial normalization. -/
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
variable {h : ℕ}

structure Criteria (n h s k r : ℕ) where
  q : ℕ
  Q : ℕ
  d : ℕ
  K : ℕ
  δ : ℝ
  γ : ℝ
  ρ : ℝ
  ν : ℝ
  τ : ℝ
  σ : ℝ
  u : ℝ
  η : ℝ
  size : 0 < n
  support : Conditions n h r s (4*k-3) d K δ γ ρ ν
  numbers : Parameters k s K q Q τ σ u η
  tall : (n:ℝ)^2 ≤ 2^k
  small : (2:ℝ)^(4*k)*ν ≤ τ
  load : 7/8 + padFee (4*k-3) s + 64*η*δ ≤ 15/16
  select : expense k r s K (weights k σ u) (prices k Q u) (scales q Q)
    (wallPrice k) (radius q k) ρ < 1
  error : (r:ℝ)*(4*n*k*τ) ≤ 1/4

lemma contradiction_gap (k : ℕ) [NeZero k] :
    mult k * pairSum k ≤ pairSum k + 1/4 := by
  have hk : (0:ℝ) < k := by exact_mod_cast NeZero.pos k
  rw [mult]
  field_simp
  linarith [pairSum_bound k]

lemma Criteria.select_core (b : Criteria n h s k r) (z : Products H s f v)
    (hr : Ready N p (4*k-3) b.K b.δ b.ρ b.ν (supports H s f) D) :
    ∃ (w : Draw (Role k) F) (o : Fin n → Fin k), Prepared H f p D b.τ b.σ b.u w o := by
  have : Nonempty ↥F := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,p.signal]; exact b.support.layer)
  have hb : Parameters k F.card b.K b.q b.Q b.τ b.σ b.u b.η := by
    rw [p.signal]; exact b.numbers
  have hc := hb.bounds n (fun j => p.lift (f j)) (fun j _ => z.left j _) (fun j _ => z.left_le j _)
  have hroom := b.support.room
  exact selection hc hr (by omega) b.support.rp.le b.load b.select

lemma Criteria.reject (b : Criteria n h s k r) (z : Products H s f v) (hf : F ∪ W ⊆ H)
    (hr : Ready N p (4*k-3) b.K b.δ b.ρ b.ν (supports H s f) D)
    (c : Prepared H f p D b.τ b.σ b.u w o) : False := by
  have hb : Parameters k F.card b.K b.q b.Q b.τ b.σ b.u b.η := by
    rw [p.signal]; exact b.numbers
  let g := fun j J => v j (actual W c.inj o) * gain w (p.lift (f j)) J
  let e := localError H f p D b.τ b.σ b.u w o
  have hs : ∀ J, (∑ j, g j J) = omitted J := gain_sum z p hf c.inj o
  have hs₁ : (∑ j, ∑ a, coeff a * g j {a}) = pairSum k + 1 := by
    rw [sum_comm,← coeff_gap]
    exact sum_congr rfl fun _ _ => by rw [← mul_sum,hs,omitted_one,sq]
  have hs₂ : (∑ j, ∑ q ∈ edges k, g j (ends q)) = pairSum k := by
    rw [sum_comm,pairSum]
    exact sum_congr rfl fun q hq => by rw [hs,omitted_pair hq]
  have he : (∑ j, e j) < 1 := c.cost
  have hh j (_ : j ∈ univ) :
      (∑ a, coeff a * g j {a}) ≤ mult k * (∑ q ∈ edges k, g j (ends q)) +
        (4*n*k*b.τ + e j/4) := localScore z hf hr b.small hb b.size b.tall c j
  have ht := sum_le_sum hh
  rw [hs₁,sum_add_distrib,← mul_sum,hs₂,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,← sum_div] at ht
  linarith [contradiction_gap k,b.error]

theorem Criteria.obstruction (b : Criteria n H.card s k r) : ¬ Represents H s k r := by
  intro h
  obtain ⟨f,v,z⟩ := normalize h
  have hb : Conditions (univ : Finset (Fin n)).card H.card r s (4*k-3)
      b.d b.K b.δ b.γ b.ρ b.ν := by rw [card_univ,Fintype.card_fin]; exact b.support
  obtain ⟨F,W,hf,p,D,hr⟩ := prepare hb (subset_univ H) (supports H s f)
  obtain ⟨w,o,hc⟩ := b.select_core z hr
  exact b.reject z hf hr hc

theorem finite (b : Criteria n h s k r) (hh : h ≤ H.card) : ¬ Represents H s k r := by
  obtain ⟨G,hg⟩ := powersetCard_nonempty.mpr hh
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hg
  subst h
  rintro ⟨u,v,hu,hv,he⟩
  exact b.obstruction ⟨u,v,hu,hv,fun t S hS => he t S (hS.trans hs)⟩

end
end FiveLog

end Lemmata.SpanningTreeXcLowerBound
