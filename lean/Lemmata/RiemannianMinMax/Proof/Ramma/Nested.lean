module

public import Lemmata.RiemannianMinMax.Proof.Ramma.Combine

@[expose] public section

namespace Lemmata.RiemannianMinMax.Ramma

open Lemmata.Riemannian Lemmata.RiemannianAcceleration

noncomputable section Nested

variable {M N : Type*} [MetricSpace M] [MetricSpace N]
  {T : M → Type*} [∀ x, NormedAddCommGroup (T x)] [∀ x, InnerProductSpace ℝ (T x)]
  [GeodesicSpace M T] {S : N → Type*} [∀ y, NormedAddCommGroup (S y)]
  [∀ y, InnerProductSpace ℝ (S y)] [GeodesicSpace N S] {D ξ : ℝ}
  {A : Domain M D ξ} {B : Domain N D ξ} {F : Game T S}

/-- The extra negation in the internal swap is cancelled. In particular the
innermost alternating update minimizes in the original first variable first. -/
theorem inner_payoff (F : Game T S) (A : Domain M D ξ) (B : Domain N D ξ)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (c : M) (d : N) :
    (((F.prox A hγ c).swap.prox B hη d).swap).f = nestedProxPayoff F.f γ η c d := by
  funext x y
  dsimp only [Game.swap, Game.prox, primalProxPayoff, nestedProxPayoff]
  ring

/-- Return a pair in the opposite order, preserving its query count. -/
def reversePair {U V : Type*} (r : Paid (V × U)) : Paid (U × V) := (r.1.swap,r.2)

/-- Convert a gap for the negative transpose back to a gap for the original game. -/
theorem reverse_spec {ε : ℝ} {r : Paid (N × M)}
    (hr : IsApproxSaddlePointOn B.X A.X F.swap.f ε r.1.1 r.1.2) :
    IsApproxSaddlePointOn A.X B.X F.f ε (reversePair r).1.1 (reversePair r).1.2 := by
  refine ⟨hr.2.1,hr.1,fun u hu v hv => ?_⟩
  simpa only [Game.swap,neg_sub_neg] using! hr.2.2 v hv u hu

/-- The alternating cost depends only on the two shifted scales and the gap. -/
def alternatingCost (A : Domain M D ξ) (B : Domain N D ξ) (a b : Scale) (τ : ℝ) :=
  alternating D (Real.sqrt (b.μ/a.μ)) (max a.G b.G) τ * (fourCost A a + fourCost B b)

/-- All middle calls share this cost. The dual acceleration is followed by
one primal response; the final response of the outer level is not included. -/
def primalCost (A : Domain M D ξ) (B : Domain N D ξ) (F : Game T S)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (σ : ℝ) :=
  let a := shifted A F.a hγ
  let b := shifted B F.b hη
  let τ := request F.b a F.cross ξ η σ
  levelCost A F.b a F.cross η σ (alternatingCost A B a b τ)

/-- Count both initial proximal calls, every projected step, every projected
relative warm start and the last dual response. -/
def total (A : Domain M D ξ) (B : Domain N D ξ) (F : Game T S)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (ε : ℝ) :=
  let σ := request F.a F.b F.cross ξ γ ε
  levelCost B F.a F.b F.cross γ ε (primalCost A B F hγ hη σ)

/-- Solve one primal regularization, with no supplied response certificates.
The middle level minimizes the upper envelope of the negative transpose. -/
def primal [HasExpMap M T] [HasExpMap N S] (A : Domain M D ξ) (B : Domain N D ξ) (F : Game T S)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (σ : ℝ) (s : M) (t : N) (c : M) : Paid (M × N) :=
  let G := (F.prox A hγ c).swap
  let τ := request G.a G.b G.cross ξ η σ
  let inner := fun d => reversePair (rabr A B (G.prox B hη d).swap τ s t)
  reversePair (level A G η σ t s inner)

theorem primal_spec [HasExpMap M T] [HasExpMap N S] {A : Domain M D ξ} {B : Domain N D ξ}
    {F : Game T S} (h : Regular A B F) {γ η σ : ℝ} (hγ : 0 < γ) (hη : 0 < η)
    (hμ : 0 < F.a.μ + γ⁻¹) (hb : 0 < F.b.μ)
    (hw : 4*F.cross^2 ≤ (F.a.μ+γ⁻¹)*(F.b.μ+η⁻¹)) (hσ : 0 < σ)
    {s c : M} {t : N} (hs : s ∈ A.X) (ht : t ∈ B.X) (hc : A.Near c) : (
    let r := primal A B F hγ hη σ s t c
    IsApproxSaddlePointOn A.X B.X (primalProxPayoff F.f γ c) σ r.1.1 r.1.2 ∧
      r.2 = primalCost A B F hγ hη σ) := by
  let G := (F.prox A hγ c).swap
  have hg : Regular B A G := (h.prox hγ hc).swap
  let τ := request G.a G.b G.cross ξ η σ
  have hτ : 0 < τ := request_pos (a := G.a) (b := G.b) hb hμ B.one hη hσ
  let inner := fun d => reversePair (rabr A B (G.prox B hη d).swap τ s t)
  let C := alternatingCost A B (shifted A F.a hγ) (shifted B F.b hη) τ
  have hsolve (d : N) (hd : B.Near d) :
      IsApproxSaddlePointOn B.X A.X (G.prox B hη d).f τ (inner d).1.1 (inner d).1.2 ∧ (inner d).2 = C := by
    have H := rabr_spec (hg.prox hη hd).swap hμ (add_pos hb (inv_pos.mpr hη)) hw hτ hs ht
    exact ⟨reverse_spec (r := rabr A B (G.prox B hη d).swap τ s t) H.1,H.2.1⟩
  have H := level_spec hg hb hμ hη hσ ht hs (solve := inner) (C := C) hsolve
  exact ⟨reverse_spec (F := F.prox A hγ c) (r := level A G η σ t s inner) H.1,H.2⟩

/-- The two accelerated levels, innermost alternating responses and two
one-sided reconstructions of the corrected RAMMA algorithm. -/
def ramma [HasExpMap M T] [HasExpMap N S] (A : Domain M D ξ) (B : Domain N D ξ) (F : Game T S)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (ε : ℝ) (s : M) (t : N) : Paid (M × N) :=
  let σ := request F.a F.b F.cross ξ γ ε
  level B F γ ε s t (primal A B F hγ hη σ s t)

/-- Finite oracle bound for RAMMA, allowing any positive proximal parameters
that decouple the innermost game. The two projections are oracles, not algorithms
for computing metric projections. -/
theorem ramma_spec [HasExpMap M T] [HasExpMap N S] {A : Domain M D ξ} {B : Domain N D ξ}
    {F : Game T S} (h : Regular A B F) (ha : 0 < F.a.μ) (hb : 0 < F.b.μ)
    {γ η ε : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hw : 4*F.cross^2 ≤ (F.a.μ+γ⁻¹)*(F.b.μ+η⁻¹))
    (hε : 0 < ε) {s : M} {t : N} (hs : s ∈ A.X) (ht : t ∈ B.X) : (
    let r := ramma A B F hγ hη ε s t
    IsApproxSaddlePointOn A.X B.X F.f ε r.1.1 r.1.2 ∧ r.2 = total A B F hγ hη ε) := by
  let σ := request F.a F.b F.cross ξ γ ε
  have hσ : 0 < σ := request_pos ha hb A.one hγ hε
  exact level_spec h ha hb hγ hε hs ht (solve := primal A B F hγ hη σ s t)
    (C := primalCost A B F hγ hη σ) (fun _ hc =>
      primal_spec h hγ hη (add_pos ha (inv_pos.mpr hγ)) hb hw hσ hs ht hc)

end Nested
end Lemmata.RiemannianMinMax.Ramma
