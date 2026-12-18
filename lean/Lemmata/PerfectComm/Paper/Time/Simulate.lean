module

public import Lemmata.PerfectComm.Paper.Time.Flow

@[expose] public section

/-! Execution of the finite command list agrees exactly with the recursive stage, even on zero-mass inputs. -/
noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical Lemmata.PerfectComm.Weighted
open Lemmata.PerfectComm.Iterated hiding width
open Paper

variable {I J : Type} {s : World I} {t : World J} {f : J → I}
  {a b k n m : I → ℕ} {α : I → Type} [∀ i, Codec (α i)] [∀ i, Fintype (α i)]
  {G : ∀ i, SimpleGraph (α i)} {U V X Y D : ∀ i, Finset (α i)}
  {L : ∀ i, Finset (Finset (α i))} {μ ν : ∀ i, α i → ℝ} {r q : I → ℝ}
  {e : I → Bool} {l : ∀ i, Logbook (α i)} {R : ∀ i, α i → Finset ℕ}
  {C : I → Slot} {P : I → Plan}

namespace Call
open Paper (width sparsity)
open Paper.Schedule (progress)
variable {A : Type} [Fintype A] [Codec A] [Nonempty A] {F : SimpleGraph A}
  {i j k J u d : ℕ} {V : Finset A} {w : A → ℝ}

theorem build_zero (h : ¬0 < Weighted.mass w V) (F : SimpleGraph A) (J u i : ℕ) :
    Det.build F J u i V w = .done V (empty A) := by
  cases i with
  | zero => rw [Det.build,Paper.Base.build,ite_eq_right h]; rfl
  | succ i => rw [Det.build,Merge.combine,ite_eq_right h]; rfl

theorem build_step (F : SimpleGraph A) (J u i : ℕ) (V : Finset A) (c : Context A) :
    Det.build F J u (i+1) V c.1 =
      (Det.build F J u i V c.1).bind fun Z ρ =>
        (shield ρ.1 (Det.build F J u i (Z \ ρ.1) (change (2^i) (progress u i) V c.1 ρ.2))).bind
          fun X σ => combine F J u i (V,c,ρ) X σ := by
  rw [Det.build.eq_2,Merge.combine]
  by_cases h : 0 < Weighted.mass c.1 V
  · simp only [ite_eq_left h,Merge.twice,Tree.bind_assoc,protect_eq,Tree.bind.eq_1,
      combine,amend,change]
    rfl
  · simp only [ite_eq_right h,build_zero h,Tree.bind.eq_1,empty,sdiff_empty,
      change,shield,combine,amend]

theorem script_eq (F : SimpleGraph A) (J u i : ℕ) (V : Finset A) (z : State A) :
    walk F J u (script i) V z =
      (shield z.1.2 (Det.build F J u i V z.1.1)).bind (back z.1 z.2.2) := by
  induction i generalizing V z with
  | zero => rw [script,walk_single]; rfl
  | succ i ih =>
    rw [script,walk,dispatch,ite_eq_right (by decide : (1:ℕ) ≠ 0),ite_eq_left rfl,
      Tree.bind,walk_append,ih,Tree.bind_assoc,build_step F J u i V z.1,shield_bind,Tree.bind_assoc]
    apply Tree.bind_congr
    intro x _
    simp only [enter,back,Tree.bind]
    rw [walk,dispatch,ite_eq_right (by decide : (2:ℕ) ≠ 0),ite_eq_right (by decide : (2:ℕ) ≠ 1),
      ite_eq_left rfl,Tree.bind,walk_append,ih,Tree.bind_assoc,shield_bind,shield_union,Tree.bind_assoc]
    apply Tree.bind_congr
    intro y _
    simp only [middle,top,List.headD_cons,List.tail_cons,back,Tree.bind]
    rw [walk_single]
    rfl

theorem full (F : SimpleGraph A) (J u d : ℕ) :
    walk F J u (script d) univ (init A) =
      (Det.build F J u d univ Finish.white).bind (back (Finish.white,∅) []) := by
  rw [script_eq]
  simp only [init,shield_empty]
end Call

end Lemmata.PerfectComm.StabGen.Time
