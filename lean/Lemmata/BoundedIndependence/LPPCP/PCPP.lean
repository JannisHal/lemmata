module

public import Lemmata.BoundedIndependence.LPPCP.DualChecks
public import Lemmata.BoundedIndependence.LPPCP.Compile
public import Lemmata.BoundedIndependence.LPPCP.Output

/-! Interface to the PCP of proximity theorem proved in `Proximity.Parity`.
Only testing systems of at most M parity checks on M input bits is required.
No gate, trace, sampler, rank, LP or hardness assumption is part of `ParityPCPP`. -/
@[expose] public noncomputable section

namespace Lemmata.BoundedIndependence

open Filter
namespace LPPCP
variable {M p q R : ℕ}

def localRejection (T : Fin R → LocalTest M p q) (z : Cube M) (π : Cube p) : ℝ :=
  (∑ i, val ((T i).reject z π)) / R

/-- The nonuniform constant-query, polynomial-size PCPP input. Each random tape
has an arbitrary Boolean predicate on q positions of the word and proof combined.
Perfect completeness is pointwise. Only strict ε-farness requires rejection. -/
def ParityPCPP : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ (ξ : ℝ) (q t : ℕ), 0 < ξ ∧ 0 < q ∧
    ∀ {M : ℕ}, 0 < M → ∀ H : Finset (Mask M), H.card ≤ M →
      ∃ (p R : ℕ) (T : Fin R → LocalTest M p q), 0 < R ∧ p+R ≤ (M+1)^t ∧
        (∀ z, passes H z → ∃ π, ∀ i, (T i).reject z π = false) ∧
        ∀ z π, (∀ y, passes H y → ε < dist z y / M) → ξ ≤ localRejection T z π

/-- Membership in the particular linear image and the conversion from arbitrary
local predicates to NAND tests are *not* extra assumptions. -/
theorem ParityPCPP.linear (pcpp : ParityPCPP) : LinearPCPP := by
  intro ε hε
  obtain ⟨ξ,q,t,hξ,hq,hver⟩ := pcpp ε hε
  obtain ⟨K,hK⟩ := Compiler.compile hq
  refine ⟨ξ,K,t,hξ,?_⟩
  intro n m M hM A B
  obtain ⟨H,hH,he⟩ := dual_checks A B
  obtain ⟨p,R,T,hR,hsize,hc,hs⟩ := hver hM H hH
  choose C hC using fun i => hK (T i)
  refine ⟨p,R,C,hR,hsize,?_,?_⟩
  · intro y
    obtain ⟨π,hπ⟩ := hc _ ((he _).mpr ⟨y,rfl⟩)
    exact ⟨π,by simp only [rejection,hC,hπ]; simp [val]⟩
  · intro z π h
    simp only [rejection,hC]
    apply hs z π
    intro w hw
    obtain ⟨y,rfl⟩ := (he w).mp hw
    exact h y

/-- Modular version of the amplifier application. `amplified_unconditional`
supplies the verifier in query form. -/
theorem amplified_of_parity_pcpp (pcpp : ParityPCPP) {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ < 1) :
    let γ := (1-ρ)/8
    ∃ (L K d t : ℕ) (c h κ : ℝ), 1 ≤ L ∧ 0 < κ ∧
      0 < mix 1 d * c / (K+1:ℝ) ∧ mix 1 d * c / (K+1:ℝ) < mix 1 d * h / (K+1:ℝ) ∧
      mix 1 d * h / (K+1:ℝ) < 1 ∧ ∀ᶠ n : ℕ in atTop,
      Nonempty (Amplified (3*n) (n*L) L (sampleSize (n*L) γ) K d t ρ c h
        (Real.exp (κ*((n*L:ℕ):ℝ)^(1/14:ℝ)))) :=
  amplified_family pcpp.linear hρ hr
end LPPCP
