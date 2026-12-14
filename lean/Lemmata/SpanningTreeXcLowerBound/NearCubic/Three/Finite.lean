module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Protect

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! Finite obstruction for unrestricted products. One family of
inequalities pays for supports, assignment, numerical exclusions,
and the geometric loss at the tips. -/
namespace ThreeLog
open Finset Real BranchingDraw BranchingLayer BranchingSpread LinearLayer FiveLog
open scoped Classical
noncomputable section
open BranchingMean (supports)
open Lemmata.SpanningTreeMinSplit (subtourSlack)
variable {n s k t r q Q K : ℕ} [NeZero k] {F W H S N : Finset (Fin n)}
  {w : Draw (Role k t) F} {o : Fin n → Fin k} {p : Panel F W s} {J : Finset (Pos k t)}
  {f : Left n r} {v : Right n k t r} {j : Fin r} {D : Fin r × Bool → Bank (Fin n)}
  {L M : Family (Fin n)} {δ μ τ σ R u η ξ : ℝ} {ρ : Bool → ℝ} {hi : Fin r → Bool}
  {i : Fin k} {h : ℕ}

structure Criteria (n h s k t r : ℕ) where
  q : ℕ
  Q : ℕ
  d : ℕ
  K : ℕ
  b : Bool → ℕ
  δ : ℝ
  γ : Bool → ℝ
  ρ : Bool → ℝ
  ν : Bool → ℝ
  τ : ℝ
  μ : ℝ
  σ : ℝ
  ξ : ℝ
  R : ℝ
  u : ℝ
  η : ℝ
  size : 0 < n
  support : Support n h r s (arity k t) d K b γ ρ ν δ τ σ ξ
  numbers : Parameters (arity k t) s K q Q μ τ σ R u η
  tall : (n:ℝ)^2 ≤ 2^(arity k t)
  bottom : (k:ℝ)*tipWt t R ≤ 1/4
  load : 1000000*η*δ + padFee (arity k t) s ≤ 1/256
  select : expense k t r s K (weights (arity k t) σ u) (charges Q R)
    (prices (arity k t) Q u) (scales q Q) (ambientFee (arity k t) s q μ τ) ξ ρ < 1
  error : (r:ℝ)*(80*n*arity k t*τ) ≤ 1/4

lemma contradiction_gap (k t : ℕ) [NeZero k] (hr : 1 ≤ R) :
    factor (fine (arity k t)) * priceSum k t R ≤ priceSum k t R + 1/4 := by
  have hk : (0:ℝ) < arity k t := by exact_mod_cast arity_pos k t
  rw [factor,LinearLayer.fine]
  field_simp
  linarith [priceSum_le k t hr]

lemma Criteria.select_core (b : Criteria n h s k t r) (z : Products H s f v)
    (hr : Stock N p (arity k t) b.K b.ρ b.δ b.τ b.σ b.ξ (supports H s f) D hi) :
    ∃ (w : Draw (Role k t) F) (o : Fin n → Fin k),
      Drawn H f p D hi b.μ b.τ b.σ b.R b.u w o := by
  have : Nonempty ↥F := Fintype.card_pos_iff.mp (by
    rw [Fintype.card_coe,p.signal]; exact b.support.sp)
  have hb : Parameters (arity k t) F.card b.K b.q b.Q b.μ b.τ b.σ b.R b.u b.η := by
    rw [p.signal]; exact b.numbers
  have hc := hb.bounds n (fun j => p.lift (f j)) (fun j _ => z.left j _) (fun j _ => z.left_le j _)
  have hroom := b.support.room
  exact selection hc hr (by omega) (fun a => (b.support.rp a).le) b.load
    (by rw [p.signal]; exact b.select)

lemma Criteria.reject (b : Criteria n h s k t r) (z : Products H s f v) (hf : F ∪ W ⊆ H)
    (hr : Stock N p (arity k t) b.K b.ρ b.δ b.τ b.σ b.ξ (supports H s f) D hi)
    (c : Drawn H f p D hi b.μ b.τ b.σ b.R b.u w o) : False := by
  have hb : Parameters (arity k t) F.card b.K b.q b.Q b.μ b.τ b.σ b.R b.u b.η := by
    rw [p.signal]; exact b.numbers
  let g := fun j J => v j (actual W c.inj o) * gain w (p.lift (f j)) J
  let e := localError H f p D hi b.τ b.σ b.R b.u w o
  have hs : ∀ J, (∑ j, g j J) = omitted J := gain_sum z p hf c.inj o
  have hs₁ : (∑ j, ∑ a, alpha b.R a * g j {a}) =
      ∑ a : Pos k t, alpha b.R a*coeff a := by
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => by rw [← mul_sum,hs,omitted_one]
  have hs₂ : (∑ j, ∑ q ∈ edges k t, wt b.R q*g j (ends q)) = priceSum k t b.R := by
    rw [sum_comm,priceSum]
    exact sum_congr rfl fun q hq => by rw [← mul_sum,hs,omitted_pair hq]
  have he : (∑ j, e j) < 1 := c.cost
  have hh j (_ : j ∈ univ) :
      (∑ a, alpha b.R a * g j {a}) ≤
        factor (fine (arity k t)) * (∑ q ∈ edges k t, wt b.R q*g j (ends q)) +
        (80*n*arity k t*b.τ + e j/4) := localScore z hf hr hb b.size b.tall c j
  have ht := sum_le_sum hh
  rw [hs₁,sum_add_distrib,← mul_sum,hs₂,sum_add_distrib,sum_const,nsmul_eq_mul,
    card_univ,Fintype.card_fin,← sum_div] at ht
  linarith [contradiction_gap k t b.numbers.ratio,b.error,b.bottom,weighted_gap k t b.R]

theorem Criteria.obstruction (b : Criteria n H.card s k t r) : ¬ Represents H s k t r := by
  intro h
  obtain ⟨f,v,z⟩ := normalize h
  have hb : Support (univ : Finset (Fin n)).card H.card r s (arity k t)
      b.d b.K b.b b.γ b.ρ b.ν b.δ b.τ b.σ b.ξ := by
    rw [card_univ,Fintype.card_fin]; exact b.support
  obtain ⟨F,W,hf,p,D,hi,hr⟩ := build_stock hb (subset_univ H) (supports H s f)
  obtain ⟨w,o,hc⟩ := b.select_core z hr
  exact b.reject z hf hr hc

theorem finite (b : Criteria n h s k t r) (hh : h ≤ H.card) : ¬ Represents H s k t r := by
  obtain ⟨G,hg⟩ := powersetCard_nonempty.mpr hh
  obtain ⟨hs,hc⟩ := mem_powersetCard.mp hg
  subst h
  rintro ⟨u,v,hu,hv,he⟩
  exact b.obstruction ⟨u,v,hu,hv,fun t S hS => he t S (hS.trans hs)⟩

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
