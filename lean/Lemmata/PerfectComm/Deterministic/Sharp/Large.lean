module

public import Lemmata.PerfectComm.Deterministic.Sharp.Cost

@[expose] public section

/-! The large-order construction. Its cost already includes the
last messages, with room in the exponent for writing the LP. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} [Fintype α] {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j d : ℕ} {a b : ℝ}
namespace Level
variable {J L : ℕ}

variable [Labels α] [Nonempty α]

def generate (G : SimpleGraph α) : Tree α Unit :=
  let L := digits (Fintype.card α)
  let J := digits L
  (make G J (depth L) univ Finish.white).bind (Finish.finish G (width J))

theorem checked (pg : Perfect G) (big : 28 ≤ digits (digits (Fintype.card α))) :
    Checked G univ (241000 * rowscale (Fintype.card α)) (generate G) (Finish.End G) := by
  let n := Fintype.card α
  let L := digits n
  let J := digits L
  let d := depth L
  obtain ⟨low,_,cap⟩ := limits big
  change L ≤ block J d at low
  change d+4 ≤ J at cap
  have ord : n < 2^(2^J) := (below n).trans_le (Nat.pow_le_pow_right (by decide) (below L).le)
  have size := make_ok pg big ord (depth_le L)
  apply (size univ Finish.white Finish.white_nn).thenDo (bits_total big)
  intro U sub l log
  have t₀ : L ≤ t J d := low.trans (enough (by omega))
  have e₀ : L ≤ e J d := low.trans (by unfold e; omega)
  exact Finish.end_ok log (by rw [card_univ]; exact below n) (digits_pos n)
    (by unfold width; have := digits_pos L; omega) sub t₀ e₀

end Level
end Lemmata.PerfectComm.StabGen.Sharp
