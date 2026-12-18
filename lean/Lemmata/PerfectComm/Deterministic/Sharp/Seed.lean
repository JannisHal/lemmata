module

public import Lemmata.PerfectComm.Deterministic.Sharp.Rescale
public import Lemmata.PerfectComm.Deterministic.Time.Trace

@[expose] public section

/-! The two budgets of the initial stage. A sparse step adds a log
entry and saves at least 1/42 of the remaining mass. Every active
step saves at least 2^(-23), even when it adds no entry. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm (Perfect digits)

variable {α : Type} [Fintype α] {G F O : SimpleGraph α} {w : α → ℝ}
  {U V X Y Z D A B H P Q : Finset α} {x y z : α} {m n i j k d : ℕ} {a b : ℝ}

namespace Seed
variable {l r : Logbook α} {f : Bool} {e t : ℕ} {R : ℝ}

def rounds (t : ℕ) := 8388608 * t
def cost (m e t : ℕ) := rounds t + m * (23*(e+m))

def Guard (R W : ℝ) (n k : ℕ) : Prop :=
  W * slow^n ≤ R ∧ W * fast^k ≤ R

omit [Fintype α] in
theorem Guard.hole {W W' : ℝ} (h : Guard R W (n+1) k) (p : 0 ≤ W) (gain : W' ≤ W * slow) :
    Guard R W' n k := by
  have sm := gain.trans (mul_le_of_le_one_right p (show slow ≤ 1 by norm_num [slow,total]))
  refine ⟨?_,(mul_le_mul_of_nonneg_right sm (pow_nonneg fast_pos k)).trans h.2⟩
  apply (mul_le_mul_of_nonneg_right gain (pow_nonneg slow_pos n)).trans
  rw [mul_assoc,← pow_succ']
  exact h.1

omit [Fintype α] in
theorem Guard.spot {W W' : ℝ} (h : Guard R W (n+1) (k+1)) (p : 0 ≤ W) (gain : W' ≤ W * fast) :
    Guard R W' n k := by
  refine ⟨(h.hole p (gain.trans (mul_le_mul_of_nonneg_left fast_le p))).1,?_⟩
  apply (mul_le_mul_of_nonneg_right gain (pow_nonneg fast_pos k)).trans
  rw [mul_assoc,← pow_succ']
  exact h.2

omit [Fintype α] in
theorem Guard.begin (p : 0 ≤ R) (t : ℕ) :
    Guard (R / 2^t) R (rounds t) (30*t) := by
  have a : slow^(rounds t) ≤ 1/(2:ℝ)^t := by
    apply shrink_pow (by norm_num [total])
    unfold rounds total
    push_cast
    linarith
  have b : fast^(30*t) ≤ 1/(2:ℝ)^t := by
    rw [pow_mul,← one_div_pow]
    exact pow_le_pow_left₀ (pow_nonneg fast_pos _) (by norm_num [fast]) _
  rw [Guard,div_eq_mul_one_div R]
  exact ⟨mul_le_mul_of_nonneg_left a p,mul_le_mul_of_nonneg_left b p⟩

omit [Fintype α] in
theorem pair_msg (hole : Hole (color G f) (normalize w V) X Y) (p : 0 < Weighted.mass w V) :
    Checked G V 1 (Tree.send V f flags fun b => if b then X else Y)
      fun U _ => Weighted.mass w U ≤ Weighted.mass w V * slow := by
  apply Checked.send (by decide) (by decide)
  · intro K cl
    by_cases ok : Disjoint K X
    · exact ⟨true,by simp [flags],ok⟩
    refine ⟨false,by simp [flags],?_⟩
    obtain ⟨x,xk,xx⟩ := not_disjoint_iff.mp ok
    apply disjoint_left.mpr
    intro y yk yy
    have ne := hole.2.2 x xx y yy
    exact other ne (cl xk yk ne.ne)
  · intro b _
    cases b
    · exact pair_gain p hole.2.1
    · exact pair_gain p hole.1

variable [Labels α]

def act (G : SimpleGraph α) (e : ℕ) (V : Finset α) (w : α → ℝ)
    (l : Logbook α) (c : Choice α) : Tree α (Logbook α) :=
  let f := c.2.1
  let X := c.2.2.1
  let Y := c.2.2.2
  if c.1 then
    (Tree.send V f flags fun b => if b then X else Y).bind fun U _ => .done U l
  else
    let F := color G f
    let q := Weighted.mass w V / 2^e
    (High.query F f V w (X ∩ V) q e).bind fun U _ =>
      .done U ((f,High.cold F w (X ∩ V) q)::l)

def tick (G : SimpleGraph α) (m e : ℕ) (w : α → ℝ) (V : Finset α) (l : Logbook α) :=
  let u := damp w 1 l
  if l.length < m ∧ 0 < Weighted.mass u V then
    act G (e+m) V u l (select G (normalize u V) V)
  else Tree.done V l

def walk (G : SimpleGraph α) (m e : ℕ) (w : α → ℝ) :
    ℕ → Finset α → Logbook α → Tree α (Logbook α)
  | 0 => Tree.done
  | i+1 => fun V l => (tick G m e w V l).bind (walk G m e w i)

def build (G : SimpleGraph α) (m e t : ℕ) : Routine α :=
  fun V w => walk G m e w (rounds t) V []

theorem succ (G : SimpleGraph α) (m e : ℕ) (w : α → ℝ) (i : ℕ) (V : Finset α) (l : Logbook α) :
    walk G m e w (i+1) V l = (walk G m e w i V l).bind (tick G m e w) := by
  induction i generalizing V l with
  | zero => simp [walk,Tree.bind,Tree.bind_done]
  | succ i ih =>
    change (tick G m e w V l).bind (walk G m e w (i+1)) =
      ((tick G m e w V l).bind (walk G m e w i)).bind (tick G m e w)
    rw [Tree.bind_assoc]
    exact congrArg (tick G m e w V l).bind (funext fun U => funext (ih U))

theorem stop (off : ¬ (l.length < m ∧ 0 < Weighted.mass (damp w 1 l) V)) :
    walk G m e w n V l = Tree.done V l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [walk,tick,ite_eq_right off,Tree.bind]; exact ih

end Seed
end Lemmata.PerfectComm.StabGen.Sharp
