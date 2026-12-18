module

public import Lemmata.PerfectComm.Paper.Det.Cost
public import Lemmata.PerfectComm.Paper.Main

@[expose] public section

/-! Running the deterministic merge at every level of the protocol. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Det
open Finset Classical Schedule
open Lemmata.PerfectComm (Perfect digits)
open StabGen (Labels)
variable {α : Type} [Fintype α] {G : SimpleGraph α} {L J d u i : ℕ}

section
variable [StabGen.Labels α] [Nonempty α]

def build (G : SimpleGraph α) (J u : ℕ) : ℕ → Routine α
  | 0 => Base.build G u
  | i+1 => Merge.combine (2^i) (progress u i) (build G J u i)
      (byAnchors G (listSize u) (2^i) (progress u i) (width u) J
        (sparsity (progress u (i+1)) (width u)))

theorem build_ok (pg : Perfect G) (h : Profile L J d u)
    (nl : Fintype.card α < 2^L) (lj : L < 2^J) (hi : i ≤ d) :
    atLevel G u i (Det.cost u i) (Det.build G J u i) := by
  induction i with
  | zero =>
    simpa only [atLevel,Det.build,Det.cost,progress,pow_zero,reserve,Nat.sub_self,mul_zero]
      using Base.base pg u
  | succ i ih =>
    have prev := Nat.le_of_succ_le hi
    have pos : 1 ≤ listSize u := by have := h.u_pos; unfold listSize; omega
    unfold atLevel
    rw [Det.build,Det.cost,pow_succ' 2 i,reserve_step]
    exact detmerge pg pos (by unfold sparsity; omega) (width_bound u)
      nl lj (sample_scale h prev) (Nat.le_of_succ_le (h.growth prev)) (k_scale h prev)
      (h.step prev).le (ih prev)

end

theorem locate (pg : Perfect G) :
    let L := digits (Fintype.card α)
    Locates G univ (2^28 * L * (digits L)^2) := by
  let L := digits (Fintype.card α)
  let J := digits L
  have cap : (univ : Finset α).card < 2^L := by rw [card_univ]; exact digits_bound _
  by_cases small : J ≤ 27
  · exact (Halving.small G cap small).pad
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  have large := profile (digits_ge_one _) (by omega : 28 ≤ digits L)
  have ne : Nonempty α := by
    by_contra! empty
    simp [J,L,digits] at small
  let := finiteLabels α
  have ok := Det.build_ok pg large (digits_bound _) (digits_bound _) le_rfl
  exact (final_tests pg large cap ok).pad (total_le large (digits_bound _))

end Lemmata.PerfectComm.Paper.Det
