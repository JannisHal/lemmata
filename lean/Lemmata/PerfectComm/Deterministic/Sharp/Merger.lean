module

public import Lemmata.PerfectComm.Deterministic.Sharp.Floor

@[expose] public section

/-! Rounding the two demands separately and paying for the clipped
weight. The additive constant in the recurrence pays for both. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Sharp
open Finset Classical Lemmata.PerfectComm.Weighted Lemmata.PerfectComm.Iterated
open Lemmata.PerfectComm.Multi (slots slot_append append_log)
open Lemmata.PerfectComm (Perfect)

variable {α : Type} {G : SimpleGraph α} {l r : Logbook α}
  {U X V : Finset α} {w : α → ℝ} {a i u m k b J : ℕ} {p : ℝ}

theorem residual {t : ℕ} (nn : NN w) (pos : 0 < Weighted.mass w V)
    (xv : X ⊆ V) (ux : U ⊆ X) (old : Weighted.mass (damp w a l) X ≤ 2*Weighted.mass w V / 2^(2*t))
    (charge : amount (unit w V) (1/2^(2*a)) U (freq r) ≤
      2 * amount (unit w V) (1/2^(2*a)) X (Plan.need l) + 3*p)
    (err : p ≤ 1 / 2^(2*t)) (goal : u+2*a+3 = 2*t) :
    Weighted.mass (damp w (2*a) r) U ≤ Weighted.mass w V / 2^u := by
  have old' : Weighted.mass (damp (unit w V) a l) X ≤ 2 / 2^(2*t) := by
    rw [unit_damp w xv]
    exact (div_le_div_of_nonneg_right old pos.le).trans_eq (by field_simp)
  have bd := (rounding (unit_nn nn V) a l X).trans
    (mul_le_mul_of_nonneg_left old' (by positivity))
  rw [amount_damp,unit_damp w (ux.trans xv)] at charge
  have cap : 2 * ((2:ℝ)^(2*a) * (2/2^(2*t))) + 3*(1/2^(2*t)) ≤ 1/2^u := by
    rw [← goal,pow_add,pow_add]
    have big : (1:ℝ) ≤ 2^(2*a) := one_le_pow₀ (by norm_num)
    field_simp
    linarith only [big]
  have out := charge.trans ((add_le_add (mul_le_mul_of_nonneg_left bd (by norm_num : (0:ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left err (by norm_num : (0:ℝ) ≤ 3))).trans cap)
  exact ((div_le_iff₀ pos).mp out).trans_eq (by ring)

namespace Level
variable [Fintype α] [Labels α] [Nonempty α]

def increase (G : SimpleGraph α) (J i : ℕ) (f : Routine α) : Routine α := fun V w =>
  if 0 < Weighted.mass w V then
    (Sharp.twice (2^i) (t J i) f V w).bind fun X l => (plan J i).both G X (unit w V) l
  else .done V []

theorem increase_ok {f : Routine α} (pg : Perfect G)
    (big : 28 ≤ J) (ord : Fintype.card α < 2^(2^J)) (le : i+1 ≤ J)
    (go : Implements G (width J) (2^i) (t J i) (e J i) b f) :
    Implements G (width J) (2^(i+1)) (t J (i+1)) (e J (i+1)) (b+b+(plan J i).price)
      (increase G J i f) := by
  intro V w nn
  unfold increase
  split
  next pos =>
    apply (Sharp.twice_ok go (power big _) V w nn).bind
    intro X xv l first
    apply (Plan.both_ok (settings big ord i) pg (unit_prob nn pos) (unit_log nn pos first.log)
      first.len X).mono le_rfl
    intro U ux r hr
    refine ⟨hr.length,ununit_log pos hr.log (fun b S mem => (hr.inside b S mem).trans xv),?_⟩
    rw [pow_succ']
    exact residual nn pos xv ux first.total hr.charge (error big i) (progress big le)
  next small =>
    have zero := le_antisymm (le_of_not_gt small) (nn.pos V)
    exact .done ⟨by simp [slots],by simp [Logged],by simp [zero]⟩

def make (G : SimpleGraph α) (J : ℕ) : ℕ → Routine α
  | 0 => Seed.build G (width J) (e J 0) (2*J)
  | i+1 => increase G J i (make G J i)

def cost (J : ℕ) : ℕ → ℕ
  | 0 => Seed.cost (width J) (e J 0) (2*J)
  | i+1 => cost J i + cost J i + (plan J i).price

theorem make_ok (pg : Perfect G) (big : 28 ≤ J) (ord : Fintype.card α < 2^(2^J))
    (le : i ≤ J) :
    Implements G (width J) (2^i) (t J i) (e J i) (cost J i) (make G J i) := by
  induction i with
  | zero =>
    rw [cost,make,t_zero big,pow_zero]
    exact Seed.implements pg (by unfold width; omega) (by unfold width; omega)
  | succ i ih =>
    rw [cost,make]
    exact increase_ok pg big ord le (ih (by omega))

end Level
end Lemmata.PerfectComm.StabGen.Sharp
