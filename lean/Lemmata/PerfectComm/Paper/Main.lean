module

public import Lemmata.PerfectComm.Paper.Build
public import Lemmata.PerfectComm.Paper.Halving
public import Lemmata.PerfectComm.Bridge

@[expose] public section

/-! The protocol of §§3–4 including its numerical coefficient. This proof
uses the reserve, the two weight floors and the reassignment lemma. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper
open Finset Classical
open Lemmata.PerfectComm Lemmata.XCLowerBounds Lemmata.ExtendedFormulations
variable {α : Type} [Fintype α] {G : SimpleGraph α}

def communicationBits (n : ℕ) := 2^18 * digits n * (digits (digits n))^2

/-- The transcript determines the actual intersection, even for empty graphs. -/
theorem locate (pg : Perfect G) :
    Locates G univ (communicationBits (Fintype.card α)) := by
  let L := digits (Fintype.card α)
  have size : (univ : Finset α).card < 2^L := by rw [card_univ]; exact Schedule.digits_bound _
  by_cases small : digits L ≤ 27
  · exact Halving.small G size small
  · let := finiteLabels α
    exact Schedule.large pg (Schedule.profile (L:=L) (Schedule.digits_ge_one _) (by omega)) size

/-- Main theorem. The communication bound feeds the rectangle factorization
and the archive's extension-complexity interface directly. -/
theorem main_bound [DecidableEq α] (pg : Perfect G) :
    (let n := Fintype.card α
     let B := 2^18 * digits n * (digits (digits n))^2
     Can (game G) B ∧ HasCliqueLift G (n + 2^B) ∧
       xc (stabPolytope G) ≤ ((n + 2^B : ℕ) : ℕ∞)) :=
  ⟨(locate pg).can,extension_of_protocol pg (locate pg).can,
    (extension_of_protocol pg (locate pg).can).xc_le⟩

end Lemmata.PerfectComm.Paper
