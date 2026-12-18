module

public import Lemmata.PerfectComm.Paper.Base
public import Lemmata.PerfectComm.Paper.Cost
public import Lemmata.PerfectComm.Paper.Merge
public import Lemmata.PerfectComm.Paper.Finish

@[expose] public section

/-! The recursive protocol and the single additional stage on the full reserve. -/
noncomputable section
namespace Lemmata.PerfectComm.Paper.Schedule
open Finset Classical
open Lemmata.PerfectComm.Weighted
open StabGen (Labels)
open StabGen.Finish (white white_nn)
variable {α : Type} [Fintype α] [StabGen.Labels α] {G : SimpleGraph α}
  {L J d u i c : ℕ} {V : Finset α} {run : Routine α}

def build (G : SimpleGraph α) (u : ℕ) : ℕ → Routine α
  | 0 => Base.build G u
  | i+1 => Merge.combine (2^i) (progress u i) (build G u i)
      (Merge.byRequests G (listSize u) (intermediate (progress u i) (width u))
        (sparsity (progress u (i+1)) (width u)))

def atLevel (G : SimpleGraph α) (u i c : ℕ) :=
  Stage G (listSize u) (2^i) (progress u i) (sparsity (progress u i) (width u))
    (reserve (listSize u) i) c

theorem build_ok (pg : Perfect G) (h : Profile L J d u) (hi : i ≤ d) :
    atLevel G u i (cost u i) (build G u i) := by
  induction i with
  | zero =>
    simpa only [atLevel,build,cost,progress,pow_zero,reserve,Nat.sub_self,mul_zero]
      using Base.base pg u
  | succ i ih =>
    have prev := Nat.le_of_succ_le hi
    have pos : 1 ≤ listSize u := by have := h.u_pos; unfold listSize; omega
    unfold atLevel
    rw [build,cost,pow_succ' 2 i,reserve_step]
    exact Merge.merge pg pos (width_bound u) (Nat.one_le_pow _ _ (by decide)) (h.step prev).le
      (h.deep prev) (ih prev)

lemma no_reserve (pg : Perfect G) (cap : V.card < 2^u) :
    Locates G V (initialCost u + 2*listSize u*(u+2)) := by
  apply checked_locates (Base.base pg u V white white_nn)
  intro Z _ ρ h
  have empty : ρ.1 = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero h.size)
  have res := (finish h cap le_rfl (show u ≤ sparsity u (width u) by unfold sparsity; omega)).2.2
  rwa [empty,sdiff_empty] at res

/-- This final step accepts either version of the merge. The second call
is applied only to the reserve, with a completely fresh unit weight. -/
lemma final_tests (pg : Perfect G) (h : Profile L J d u) (cap : V.card < 2^L)
    (go : atLevel G u d c run) :
    Locates G V (c + (2*listSize u*(L+2) +
      (initialCost (3*J) + 2*listSize (3*J)*(3*J+2)))) := by
  apply checked_locates (go V white white_nn)
  intro Z _ ρ out
  have tl : L ≤ progress u d := Nat.le_of_succ_le h.enough
  have el : L ≤ sparsity (progress u d) (width u) := by unfold sparsity; omega
  have main := (finish out cap tl el).2.2
  -- Build the reserve lists before either player names a vertex.
  let X := Z \ ρ.1
  let post (W : Finset α) (σ : Report α) := ∃ Y, W = X ∪ Y ∧
    Valid G white ρ.1 (listSize (3*J)) 1 (3*J) (sparsity (3*J) (width (3*J))) 0 Y σ
  have extra := Base.base pg (3*J) ρ.1 white white_nn
  have held : ρ.1 ∪ X = Z := union_sdiff_of_subset out.held
  have keep : StabGen.Checked G Z (initialCost (3*J))
      (protect X (Base.build G (3*J) ρ.1 white) (fun Y σ => .done (Y ∪ X) σ)) post := by
    conv => arg 2; rw [← held]
    apply protect_ok extra (c:=0) le_rfl
    exact fun Y _ σ info => .done ⟨Y,union_comm ..,info⟩
  rw [add_left_comm]
  apply checked_locates keep
  rintro _ _ σ ⟨Y,rfl,ok⟩
  have empty : σ.1 = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero ok.size)
  have last := (finish ok (out.size.trans_lt h.reserve_small)
    le_rfl (by unfold sparsity; omega)).2.2
  rw [empty,sdiff_empty] at last
  exact union_locates main last

theorem large (pg : Perfect G) (h : Profile L J d u) (cap : V.card < 2^L) :
    Locates G V (2^18*L*J^2) :=
  (final_tests pg h cap (build_ok pg h le_rfl)).pad h.bits

end Lemmata.PerfectComm.Paper.Schedule
