module

public import Lemmata.PerfectComm.Deterministic.Parameters

@[expose] public section

/-! Composition of two stages and the deterministic compression. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots slot_total slot_append append_log)
open Lemmata.PerfectComm (Perfect)

variable {α : Type} {G : SimpleGraph α} {l r : Logbook α}
  {U X V : Finset α} {w : α → ℝ} {a e i t u m k b : ℕ}

abbrev Routine (α : Type) := Finset α → (α → ℝ) → Tree α (Logbook α)

structure Stage (G : SimpleGraph α) (w : α → ℝ) (V : Finset α)
    (m a t e : ℕ) (U : Finset α) (l : Logbook α) : Prop where
  len : ∀ f, slots f l ≤ m
  log : Logged G w (Weighted.mass w V / 2^e) l
  total : Weighted.mass (damp w a l) U ≤ Weighted.mass w V / 2^t

def Implements (G : SimpleGraph α) (m a t e b : ℕ) (f : Routine α) :=
  ∀ V w, NN w → Checked G V b (f V w) (Stage G w V m a t e)

def twice (a : ℕ) (f : Routine α) : Routine α := fun V w =>
  (f V w).bind fun U l =>
    (f U (damp w a l)).bind fun X r => .done X (r ++ l)

theorem twice_ok {f : Routine α} (go : Implements G m a t (256*k) b f) (limit : a*m ≤ 4*k) :
    Implements G (2*m) a (2*t) (128*k) (b+b) (twice a f) := by
  intro V w nn
  apply (go V w nn).bind
  intro U sub l left
  apply (go U (damp w a l) (damp_nn nn _ _)).thenDo (n:=0) le_rfl
  intro X _ r right
  have bound : l.length ≤ m+m := by rw [slot_total]; exact Nat.add_le_add (left.len true) (left.len false)
  have size : 128*k+a*l.length ≤ 256*k := by
    have cost := Nat.mul_le_mul_left a bound
    rw [mul_add] at cost
    omega
  have le := (damp_total nn a l U).trans (nn.mono sub)
  have logs := step_original nn le size right.log
  have prev := left.log.mono (div_le_div_of_nonneg_left (nn.pos V) (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by omega : 128*k ≤ 256*k)))
  apply Checked.done
  refine ⟨?_,append_log logs prev,?_⟩
  · intro f
    rw [slot_append,two_mul]
    exact Nat.add_le_add (right.len f) (left.len f)
  · rw [damp_append,two_mul,pow_add,← div_div]
    exact right.total.trans (div_le_div_of_nonneg_right left.total (by positivity))

variable [Fintype α] [Labels α] [Nonempty α]

def increase (G : SimpleGraph α) (m a k : ℕ) (f : Routine α) : Routine α := fun V w =>
  if 0 < Weighted.mass w V then
    (twice a f V w).bind fun X l => (Params.plan m a k).both G X (unit w V) l
  else .done V []

theorem increase_ok {f : Routine α} (pg : Perfect G)
    (valid : Params.Bounds (Fintype.card α) m a k)
    (limit : a*m ≤ 4*k) (time : t ≤ 3*k) (goal : u+2*a+3 ≤ 2*t)
    (go : Implements G m a t (256*k) b f) :
    Implements G m (2*a) u (512*k) (b+b+(Params.plan m a k).price) (increase G m a k f) := by
  intro V w nn
  unfold increase
  split
  next pos =>
    apply (twice_ok go limit V w nn).bind
    intro X xv l first
    apply (Plan.both_ok valid.valid pg (unit_prob nn pos) (unit_log nn pos first.log)
      first.len X).mono le_rfl
    intro U ux r hr
    refine ⟨hr.length,ununit_log pos hr.log (fun b S mem => (hr.inside b S mem).trans xv),?_⟩
    exact residual_bound nn pos xv ux first.total hr.charge (valid.error time) goal
  next small =>
    have zero := le_antisymm (le_of_not_gt small) (nn.pos V)
    exact .done ⟨by simp [slots],by simp [Logged],by simp [zero]⟩

end Lemmata.PerfectComm.StabGen
