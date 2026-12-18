module

public import Lemmata.PerfectComm.Deterministic.Sharp.PlanTime
public import Lemmata.PerfectComm.Deterministic.Time.Dispatch

@[expose] public section

/-! Running the same command sequence with the numerical parameters.
The intermediate state now stores the clipped second-call weights. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time.Precise
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open StabGen.Sharp

variable {A : Type} [Fintype A] [Codec A] [Nonempty A] {H i k : ℕ}
    {G : SimpleGraph A} {V : Finset A} {μ : A → ℝ} {l : Logbook A}

def middle (H j : ℕ) (z : State A) : State A :=
  let t := saved z
  (clip t.2.1 (2^j) (Level.t H j) z.2.1,[],(t.1,t.2.1,z.2.1)::z.2.2.tail)

def merge (G : SimpleGraph A) (H j : ℕ) (t : Saved A) (V : Finset A) (r : Logbook A) :=
  if 0 < Weighted.mass t.2.1 t.1 then
    (Level.plan H j).both G V (unit t.2.1 t.1) (r ++ t.2.2)
  else Tree.done V []

def dispatch (G : SimpleGraph A) (H : ℕ) (c : Command) (V : Finset A) (z : State A) :
    Tree A (State A) :=
  if c.1 = 0 then
    (Seed.build G (Level.width H) (Level.e H 0) (2*H) V z.1).bind (back z.1 z.2.2)
  else if c.1 = 1 then .done V (enter V z)
  else if c.1 = 2 then .done V (middle H c.2 z)
  else (merge G H c.2 (saved z) V z.2.1).bind (back (saved z).2.1 z.2.2.tail)

def walk (G : SimpleGraph A) (H : ℕ) :
    List Command → Finset A → State A → Tree A (State A)
  | [],V,z => .done V z
  | c::cs,V,z => (dispatch G H c V z).bind (walk G H cs)

theorem walk_append (L M : List Command) (V : Finset A) (z : State A) :
    walk G H (L ++ M) V z = (walk G H L V z).bind (walk G H M) := by
  induction L generalizing V z with
  | nil => rfl
  | cons c L ih =>
    simp only [List.cons_append,walk,Tree.bind_assoc]
    exact congrArg _ (funext fun U => funext (ih U))

theorem walk_single (c : Command) (V : Finset A) (z : State A) :
    walk G H [c] V z = dispatch G H c V z := by
  rw [walk]
  exact Tree.bind_done _

theorem walk_succ {L : List Command} (h : i < L.length) (V : Finset A) (z : State A) :
    walk G H (L.take (i+1)) V z =
      (walk G H (L.take i) V z).bind (dispatch G H L[i]) := by
  rw [List.take_succ_eq_append_getElem h,walk_append]
  congr 1
  funext U w
  exact walk_single ..

theorem walk_mono (G : SimpleGraph A) (H : ℕ) (L : List Command) (V : Finset A) (z : State A) :
    Monotone fun k => (walk G H (L.take k) V z).nodes := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i < L.length
  · rw [walk_succ h]
    exact Tree.nodes_le_bind ..
  · rw [List.take_of_length_le (not_lt.mp h),List.take_of_length_le (by omega)]

omit [Fintype A] [Codec A] [Nonempty A] in
@[simp] theorem clip_nil (w : A → ℝ) (a t : ℕ) : clip w a t [] = w := by
  funext x
  simp [clip,freq,hits]

theorem make_zero (h : ¬0 < Weighted.mass μ V) (G : SimpleGraph A) (H i : ℕ) :
    Level.make G H i V μ = .done V [] := by
  cases i with
  | zero =>
    rw [Level.make,Seed.build]
    exact Seed.stop (by simp [h])
  | succ i => rw [Level.make,Level.increase,ite_eq_right h]

theorem make_step (G : SimpleGraph A) (H i : ℕ) (V : Finset A) (μ : A → ℝ) :
    Level.make G H (i+1) V μ =
      (Level.make G H i V μ).bind fun U l =>
        (Level.make G H i U (clip μ (2^i) (Level.t H i) l)).bind fun W r =>
          merge G H i (V,μ,l) W r := by
  simp only [Level.make.eq_2,Level.increase]
  by_cases h : 0 < Weighted.mass μ V
  · simp only [ite_eq_left h,Sharp.twice,Tree.bind_assoc,Tree.bind.eq_1,merge]
  · simp only [ite_eq_right h,make_zero h,Tree.bind.eq_1,clip_nil,merge]

theorem walk_script (G : SimpleGraph A) (H i : ℕ) (V : Finset A) (z : State A) :
    walk G H (script i) V z = (Level.make G H i V z.1).bind (back z.1 z.2.2) := by
  induction i generalizing V z with
  | zero => rw [script,walk_single]; rfl
  | succ i ih =>
    rw [script,walk,dispatch,ite_eq_right (by decide : (1:ℕ) ≠ 0),ite_eq_left rfl,
      Tree.bind,walk_append,ih,Tree.bind_assoc,make_step,Tree.bind_assoc]
    apply Tree.bind_congr
    intro x _
    simp only [enter,back,Tree.bind]
    rw [walk,dispatch,ite_eq_right (by decide : (2:ℕ) ≠ 0),ite_eq_right (by decide : (2:ℕ) ≠ 1),
      ite_eq_left rfl,Tree.bind,walk_append,ih,Tree.bind_assoc,Tree.bind_assoc]
    apply Tree.bind_congr
    intro y _
    simp only [middle,saved,List.headD_cons,List.tail_cons,back,Tree.bind]
    rw [walk_single]
    rfl

end Lemmata.PerfectComm.StabGen.Time.Precise
