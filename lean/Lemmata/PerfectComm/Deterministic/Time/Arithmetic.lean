module

public import Lemmata.PerfectComm.Deterministic.Time.Logic

@[expose] public section

/-! Exact rational arithmetic. A natural number can be manipulated in binary.
Using it as an exponent of two requires an additional bound on its value. -/

noncomputable section
namespace Lemmata.PerfectComm.StabGen.Time
open Finset Classical

variable {I J K : Type} {s : World I} {t : World J} {w : World K} {f : J → I} {g : K → J}
  {x y : I → Word} {a b : I → ℕ} {α β : I → Type} [∀ i, Codec (α i)] [∀ i, Codec (β i)]
  {u : ∀ i, α i} {v : ∀ i, β i} {p q : I → Prop}

variable {r z : I → ℝ}

theorem Short.bits (h : Short s r) : ∃ c, ∀ i, Bits (r i) (budget s c i) := by
  obtain ⟨c,hc⟩ := h
  exact ⟨c,fun i => (hc i).of_cell⟩

theorem Short.cast (h : Short s a) : Short s (fun i => (a i:ℝ)) := h

theorem Short.natBits (h : Small s b) (le : ∀ i, a i ≤ 2^(b i)) : Short s a :=
  Short.real (f:=fun i => (a i:ℝ)) h (fun i => Bits.nat (le i))

namespace Known

theorem nat (s : World I) (a : ℕ) : Known s (fun _ => a) :=
  Seen.nat s a

theorem cast (h : Known s a) : Known s (fun i => (a i:ℝ)) := h

theorem real (s : World I) (n : ℕ) : Known s (fun _ => (n:ℝ)) := (nat s n).cast

theorem zero (s : World I) : Known s (fun _ => (0:ℝ)) := by simpa using real s 0

theorem one (s : World I) : Known s (fun _ => (1:ℝ)) := by simpa using real s 1

theorem two (s : World I) : Known s (fun _ => (2:ℝ)) := by simpa using real s 2

theorem neg (h : Known s r) : Known s (fun i => -r i) := by
  obtain ⟨c,hc⟩ := h.short.bits
  exact h.atom .neg (Short.real (Small.budget s c) (fun i => (hc i).neg)) (fun _ => rfl)

theorem inv (h : Known s r) : Known s (fun i => (r i)⁻¹) := by
  obtain ⟨c,hc⟩ := h.short.bits
  exact h.atom .inv (Short.real (Small.budget s c) (fun i => (hc i).inv)) (fun _ => rfl)

theorem mul (h : Known s r) (g : Known s z) : Known s (fun i => r i * z i) := by
  obtain ⟨c,hc⟩ := h.short.bits
  obtain ⟨d,hd⟩ := g.short.bits
  exact (h.pair g).atom .mul (Short.real ((Small.budget s c).add (Small.budget s d))
    (fun i => (hc i).mul (hd i))) (fun i => by simp [Op.eval])

theorem add (h : Known s r) (g : Known s z) : Known s (fun i => r i + z i) := by
  obtain ⟨c,hc⟩ := h.short.bits
  obtain ⟨d,hd⟩ := g.short.bits
  exact (h.pair g).atom .add (Short.real (((Small.budget s c).add (Small.budget s d)).add
    (Small.const _ 1)) (fun i => (hc i).add (hd i))) (fun i => by simp [Op.eval])

theorem sub (h : Known s r) (g : Known s z) : Known s (fun i => r i - z i) :=
  (h.add g.neg).congr (fun _ => (sub_eq_add_neg ..).symm)

theorem div (h : Known s r) (g : Known s z) : Known s (fun i => r i / z i) :=
  (h.mul g.inv).congr (fun _ => (div_eq_mul_inv ..).symm)

theorem pow (h : Known s r) (m : ℕ) : Known s (fun i => r i ^ m) := by
  induction m with
  | zero => simpa using one s
  | succ m ih => simpa only [pow_succ] using ih.mul h

theorem floor (h : Known s r) : Known s (fun i => ⌊r i⌋₊) := by
  obtain ⟨c,hc⟩ := h.short.bits
  refine h.atom .floor (Short.natBits (Small.budget s c) (fun i => ?_)) (fun _ => rfl)
  apply Nat.floor_le_of_le
  push_cast
  exact (le_abs_self _).trans (hc i).abs_le

theorem le (h : Known s r) (g : Known s z) : Truth s (fun i => r i ≤ z i) :=
  (h.leCode g).congr (fun i => by simp [le_iff_lt_or_eq,List.cons_lt_cons_iff])

theorem lt (h : Known s r) (g : Known s z) : Truth s (fun i => r i < z i) :=
  (g.le h).not.congr (fun _ => not_le)

theorem min (h : Known s r) (g : Known s z) : Known s (fun i => Min.min (r i) (z i)) :=
  (Known.ite (h.le g) h g).congr fun _ => (min_def ..).symm

theorem max (h : Known s r) (g : Known s z) : Known s (fun i => Max.max (r i) (z i)) :=
  (Known.ite (h.le g) g h).congr fun _ => (max_def ..).symm

theorem abs (h : Known s r) : Known s (fun i => |r i|) :=
  (h.max h.neg).congr (fun _ => abs_eq_max_neg.symm)

theorem nle (h : Known s a) (g : Known s b) : Truth s (fun i => a i ≤ b i) :=
  (h.cast.le g.cast).congr (fun _ => Nat.cast_le)

theorem nlt (h : Known s a) (g : Known s b) : Truth s (fun i => a i < b i) :=
  (h.cast.lt g.cast).congr (fun _ => Nat.cast_lt)

theorem nmin (h : Known s a) (g : Known s b) : Known s (fun i => Min.min (a i) (b i)) :=
  (Known.ite (h.nle g) h g).congr fun _ => (min_def ..).symm

theorem nmax (h : Known s a) (g : Known s b) : Known s (fun i => Max.max (a i) (b i)) :=
  (Known.ite (h.nle g) g h).congr fun _ => (max_def ..).symm

theorem nadd (h : Known s a) (g : Known s b) : Known s (fun i => a i + b i) :=
  (h.cast.add g.cast).code (fun _ => by simp)

theorem nmul (h : Known s a) (g : Known s b) : Known s (fun i => a i * b i) :=
  (h.cast.mul g.cast).code (fun _ => by simp)

theorem nsub (h : Known s a) (g : Known s b) : Known s (fun i => a i - b i) :=
  (h.cast.sub g.cast).floor.congr (fun _ => by simp [Nat.floor_sub_natCast])

theorem npow (h : Known s a) (m : ℕ) : Known s (fun i => a i ^ m) :=
  (h.cast.pow m).code (fun _ => by simp)

theorem half (h : Known s a) : Known s (fun i => a i / 2) := by
  obtain ⟨c,hc⟩ := h.short.cast.bits
  exact h.atom .half (Short.natBits (Small.budget s c)
    (fun i => (Nat.div_le_self _ _).trans (hc i).nat_bound)) (fun _ => by simp [Op.eval])

theorem digits (h : Known s a) : Known s (fun i => Nat.log 2 (a i) + 1) := by
  obtain ⟨c,hc⟩ := (h.nadd (nat s 1)).short.cast.bits
  exact h.atom .digits (Short.natBits (Small.budget s c)
    (fun i => (Nat.add_le_add_right (Nat.log_le_self _ _) _).trans (hc i).nat_bound))
    (fun _ => by simp [Op.eval])

theorem npow2 (h : Known s a) (small : Small s a) : Known s (fun i => 2^(a i) : I → ℕ) :=
  h.atom .pow2 (Short.natBits small (fun _ => le_rfl)) (fun _ => by simp [Op.eval])

theorem pow2 (h : Known s a) (small : Small s a) : Known s (fun i => (2:ℝ)^(a i)) :=
  (h.npow2 small).cast.congr (fun _ => by simp)

end Known
end Lemmata.PerfectComm.StabGen.Time
