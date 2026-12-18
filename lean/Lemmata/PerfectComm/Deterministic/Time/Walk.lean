module

public import Lemmata.PerfectComm.Deterministic.Time.Limits

@[expose] public section

/-! A finite-control traversal of the recursive construction. Every command
acts on all current leaves by the same uniform transition. The command
list has length 4·2^d−3. A saved frame retains the parent set, original
weights and first result until both recursive calls are complete. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
variable {A : Type} [Fintype A] [Codec A] [Nonempty A] {m i k d : ℕ}
    {G : SimpleGraph A} {V : Finset A} {μ : A → ℝ} {l : Logbook A}

abbrev Command := ℕ × ℕ
abbrev Saved (A : Type) := Finset A × (A → ℝ) × Logbook A
abbrev State (A : Type) := (A → ℝ) × Logbook A × List (Saved A)

def script : ℕ → List Command
  | 0 => [(0,0)]
  | i+1 => (1,0) :: (script i ++ ((2,i) :: (script i ++ [(3,i)])))

theorem script_length (i : ℕ) : (script i).length + 3 = 4*2^i := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [script,List.length_cons,List.length_append,List.length_nil,pow_succ]; omega

theorem command_le {x : Command} (hx : x ∈ script i) : x.1 ≤ 3 ∧ x.2 ≤ i := by
  induction i with
  | zero => rw [script,List.mem_singleton] at hx; rw [hx]; decide
  | succ i ih =>
    simp only [script,List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | m | rfl | m | rfl
    · simp
    · exact ⟨(ih m).1,Nat.le_succ_of_le (ih m).2⟩
    · simp
    · exact ⟨(ih m).1,Nat.le_succ_of_le (ih m).2⟩
    · simp

def saved (z : State A) : Saved A := z.2.2.headD (∅,z.1,[])

def back (w : A → ℝ) (s : List (Saved A)) (V : Finset A) (l : Logbook A) :
    Tree A (State A) := .done V (w,l,s)

def enter (V : Finset A) (z : State A) : State A :=
  (z.1,[],(V,z.1,[])::z.2.2)

def middle (j : ℕ) (z : State A) : State A :=
  let t := saved z
  (damp t.2.1 (4*2^j) z.2.1,[],(t.1,t.2.1,z.2.1)::z.2.2.tail)

def merge (G : SimpleGraph A) (m j : ℕ) (t : Saved A) (V : Finset A) (r : Logbook A) :=
  if 0 < Weighted.mass t.2.1 t.1 then
    (Params.plan m (4*2^j) (m*2^j)).both G V (unit t.2.1 t.1) (r ++ t.2.2)
  else Tree.done V []

def dispatch (G : SimpleGraph A) (d m : ℕ) (c : Command) (V : Finset A) (z : State A) :
    Tree A (State A) :=
  if c.1 = 0 then (Base.run G d m m V z.1).bind (back z.1 z.2.2)
  else if c.1 = 1 then .done V (enter V z)
  else if c.1 = 2 then .done V (middle c.2 z)
  else (merge G m c.2 (saved z) V z.2.1).bind (back (saved z).2.1 z.2.2.tail)

def walk (G : SimpleGraph A) (d m : ℕ) :
    List Command → Finset A → State A → Tree A (State A)
  | [],V,z => .done V z
  | c::cs,V,z => (dispatch G d m c V z).bind (walk G d m cs)

theorem walk_append (L M : List Command) (V : Finset A) (z : State A) :
    walk G d m (L ++ M) V z = (walk G d m L V z).bind (walk G d m M) := by
  induction L generalizing V z with
  | nil => rfl
  | cons c L ih =>
    simp only [List.cons_append,walk,Tree.bind_assoc]
    exact congrArg _ (funext fun U => funext (ih U))

theorem walk_single (c : Command) (V : Finset A) (z : State A) :
    walk G d m [c] V z = dispatch G d m c V z := by
  rw [walk]
  exact Tree.bind_done _

theorem walk_succ {L : List Command} (h : i < L.length) (V : Finset A) (z : State A) :
    walk G d m (L.take (i+1)) V z =
      (walk G d m (L.take i) V z).bind (dispatch G d m L[i]) := by
  rw [List.take_succ_eq_append_getElem h,walk_append]
  congr 1
  funext U w
  exact walk_single ..

theorem walk_mono (G : SimpleGraph A) (d m : ℕ) (L : List Command) (V : Finset A) (z : State A) :
    Monotone fun k => (walk G d m (L.take k) V z).nodes := by
  apply monotone_nat_of_le_succ
  intro i
  by_cases h : i < L.length
  · rw [walk_succ h]
    exact Tree.nodes_le_bind ..
  · rw [List.take_of_length_le (not_lt.mp h),List.take_of_length_le (by omega)]

omit [Nonempty A] in
theorem base_zero (h : ¬0 < Weighted.mass μ V) (G : SimpleGraph A) (d m k : ℕ) :
    Base.run G d m k V μ = .done V [] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [Base.run.eq_2,ih,Tree.bind,damp_nil,Base.step,ite_eq_right h,List.nil_append]

theorem make_zero (h : ¬0 < Weighted.mass μ V) (G : SimpleGraph A) (d m i : ℕ) :
    Build.make G d m i V μ = .done V [] := by
  cases i with
  | zero => exact base_zero h ..
  | succ i => rw [Build.make,increase,ite_eq_right h]

theorem make_step (G : SimpleGraph A) (d m i : ℕ) (V : Finset A) (μ : A → ℝ) :
    Build.make G d m (i+1) V μ =
      (Build.make G d m i V μ).bind fun U l =>
        (Build.make G d m i U (damp μ (4*2^i) l)).bind fun W r =>
          merge G m i (V,μ,l) W r := by
  simp only [Build.make.eq_2,increase]
  by_cases h : 0 < Weighted.mass μ V
  · simp only [ite_eq_left h,twice,Tree.bind_assoc,Tree.bind.eq_1,merge]
  · simp only [ite_eq_right h,make_zero h,Tree.bind.eq_1,damp_nil,merge]

theorem walk_script (G : SimpleGraph A) (d m i : ℕ) (V : Finset A) (z : State A) :
    walk G d m (script i) V z = (Build.make G d m i V z.1).bind (back z.1 z.2.2) := by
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

end Lemmata.PerfectComm.StabGen.Time
