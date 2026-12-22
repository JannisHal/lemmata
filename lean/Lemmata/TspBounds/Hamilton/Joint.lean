module

public import Lemmata.TspBounds.Hamilton.Costs

@[expose] public section

namespace Lemmata.TspBounds
open Lemmata.BoundedIndependence

noncomputable section
namespace Hamilton
open FixedHost FixedHost.Rank FixedHost.Rank.PSD
open Finset
open scoped BigOperators
open Real (exp)

variable {X Y I J : Type}
variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
variable [Fintype I] [DecidableEq I] [Nonempty I]
variable [Fintype J] [DecidableEq J] [Nonempty J]
variable {φ : X → Cube I} {ψ : Y → Cube I} {d t : ℕ}

def Both (A : X → Y → ℝ) (B α k : ℝ) : Prop :=
  ∀ (E R : Type) [AddCommGroup E] [Module ℝ E] [Fintype R],
    (∀ H : R → Form E, Model A B α (Feasible H) → Large k R) ∧
    (∀ Q : Pencil E R, Model A B α Q.ok → Large k R)

/-- Uniform host choice precedes the choice of prices, ratio, and model. -/
theorem one_for_all_prices (host : Y → J) (onto : Function.Surjective host)
    (hφ : UniformTo φ t) (hψ : UniformTo ψ t) (hd : 2*d ≤ t) (hd' : 1 ≤ d) :
    ∃ j, ∀ (N θ κ : ℝ), 0 < θ → θ ≤ 1 →
      ((N ≤ 24.000001 * (Fintype.card I : ℝ) ∧ κ = 0.015855) ∨
       (N ≤ 36.000001 * (Fintype.card I : ℝ) ∧ κ = 0.01057)) →
      Both (piece (cost N (4*θ) φ ψ) host j)
        (N + θ*0.38053*(Fintype.card I)) (1+θ*κ)
        (0.000001 * exp (growth 0.000001 * d) / (Fintype.card J : ℝ)) := by
  obtain ⟨j,h⟩ := one_host host hφ hψ hd hd' (η := 0.000001) (by norm_num) (by norm_num)
  obtain ⟨y,hy⟩ := onto j
  let : Nonempty {y // host y = j} := ⟨⟨y,hy⟩⟩
  let ψj : {y // host y = j} → Cube I := fun z => ψ z.val
  change Hard (distance φ ψj 0.000001) _ at h
  refine ⟨j,?_⟩
  intro N θ κ hp hu hb E R _ _ _
  have g := continuum hp hu (by positivity) hb
  exact ⟨fun _ F => large_LP g h F,fun _ F => large_SDP g h F⟩

end Hamilton
