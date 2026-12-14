module

public import Lemmata.SpanningTreeXcLowerBound.NearCubic.Three.Actual

@[expose] public section

namespace Lemmata.SpanningTreeXcLowerBound

/-! For a positive right coefficient, every listed pair is either
inactive for that comparison or would certify a tight support row. -/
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
  {i : Fin k} {h : Fin t}

open BranchingLists

omit [NeZero k] in
lemma support_mass (p : Panel F W s) (hf : F ∪ W ⊆ H)
    (f : Left n r) (j : Fin r) {v : Fin n} (hv : v ∈ F) :
    mean F (fun X => if v ∈ X then 0 else present (p.lift (f j)) X) ≤
      mass p (omitLabel (supports H s f j) v) := by
  apply ber_mono (by norm_num) (by norm_num)
  intro X hx
  have hn : 0 ≤ p.lift (event (omitLabel (supports H s f j) v)) X :=
    BranchingMean.event_nn _ _
  split
  · exact hn
  next hvx =>
    by_cases hh : 0 < p.lift (f j) X
    · have hu : v ∉ p.row X := by
        intro hz
        have hm : v ∈ p.row X ∩ F := mem_inter.mpr ⟨hz,hv⟩
        rw [p.keeps hx] at hm
        exact hvx hm
      have hm : p.row X ∈ omitLabel (supports H s f j) v :=
        mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨(p.sub hx).trans hf,p.size hx⟩,hh⟩,hu⟩
      rw [present,yes hh]
      exact (ite_eq_left hm).ge
    · rw [present,no hh]
      exact hn

omit [NeZero k] in
lemma Stock.bound (hr : Stock N p (arity k t) K ρ δ τ σ ξ (supports H s f) D hi)
    (l : Tier) (j : Fin r) (v : Fin n) (hv : v ∈ F)
    (hn : v ∉ (D (j,bankAt hi j l)).active) :
    mass p (omitLabel (supports H s f j) v) ≤ cutoffAt τ σ l := by
  rcases l with _ | (_|_)
  · exact hr.low _ _ hv hn
  · exact hr.high _ _ hv hn
  · exact hr.high _ _ hv hn

def passes (H : Finset (Fin n)) (f : Left n r) (p : Panel F W s)
    (D : Fin r × Bool → Bank (Fin n)) (hi : Fin r → Bool) (τ σ R u : ℝ)
    (w : Draw (Role k t) F) (o : Fin n → Fin k) (j : Fin r) (l : Tier) :=
  Good W (supports H s f j) (D (j,bankAt hi j l))
    (lists n (arity k t) τ σ R F (p.lift (f j)) l)
    (nearLists n (arity k t) τ σ u F (p.lift (f j)) l) w o

lemma protect (z : Products H s f v) (hf : F ∪ W ⊆ H)
    (hr : Stock N p (arity k t) K ρ δ τ σ ξ (supports H s f) D hi)
    (hw : Function.Injective (value w)) (hb : 0 < v j (actual W hw o)) :
    Use n w τ σ R u (p.lift (f j)) (passes H f p D hi τ σ R u w o j) := by
  refine ⟨fun _ hc => hc.safe,fun _ hc => hc.fine,?_⟩
  intro l hc i a he
  have hv : low w i a ∉ (D (j,bankAt hi j l)).active := by
    intro ha
    obtain ⟨X,hX,hz⟩ := (hc.witness i a he ha).zero hw
    obtain ⟨hX',hp⟩ := mem_filter.mp hX
    exact hp.ne' (z.one _ hb (mem_powersetCard.mp hX').1 hz)
  have hv' : low w i a ∈ F := (w _).property
  exact (support_mass p hf f j hv').trans (hr.bound l j _ hv' hv)

def Drawn (H : Finset (Fin n)) (f : Left n r) (p : Panel F W s)
    (D : Fin r × Bool → Bank (Fin n)) (hi : Fin r → Bool)
    (μ τ σ R u : ℝ) (w : Draw (Role k t) F) (o : Fin n → Fin k) :=
  Selected W (supports H s f) D hi (fun j => lists n (arity k t) τ σ R F (p.lift (f j)))
    (fun j => nearLists n (arity k t) τ σ u F (p.lift (f j)))
    (fun j => ambient n μ τ (p.lift (f j))) (weights (arity k t) σ u) w o

def localError (H : Finset (Fin n)) (f : Left n r) (p : Panel F W s)
    (D : Fin r × Bool → Bank (Fin n)) (hi : Fin r → Bool) (τ σ R u : ℝ)
    (w : Draw (Role k t) F) (o : Fin n → Fin k) (j : Fin r) :=
  debit (arity k t) σ u (passes H f p D hi τ σ R u w o j)

lemma localScore (z : Products H s f v) (hf : F ∪ W ⊆ H)
    (hr : Stock N p (arity k t) K ρ δ τ σ ξ (supports H s f) D hi)
    (b : Parameters (arity k t) F.card K q Q μ τ σ R u η) (hn : 0 < n)
    (hp : (n:ℝ)^2 ≤ 2^(arity k t))
    (c : Drawn H f p D hi μ τ σ R u w o) (j : Fin r) :
    Score R w (v j (actual W c.inj o)) (p.lift (f j))
      (80*n*arity k t*τ + localError H f p D hi τ σ R u w o j / 4) := by
  have he (i) (_ : i ∈ univ) : 0 ≤ localError H f p D hi τ σ R u w o i :=
    debit_nn _ _ b.high.pos.le (zero_le_one.trans b.coarse)
  have hs : (∑ i, localError H f p D hi τ σ R u w o i) < 1 := c.cost
  rcases (z.right j (actual W c.inj o)).eq_or_lt with hz | hb
  · rw [← hz]
    have := b.mp.trans_le b.mt
    have := he j (mem_univ _)
    exact (zero_score _ _ _).enlarge (by positivity)
  have h := c.limited j
  exact switch_score b hn hp (actual_control z p hf c.inj o hb) ⟨c.inj,h.1,h.2,b.mp.le⟩
    (protect z hf hr c.inj hb) ((single_le_sum he (mem_univ j)).trans_lt hs)

end
end ThreeLog

end Lemmata.SpanningTreeXcLowerBound
