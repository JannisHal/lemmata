module

public import Lemmata.PerfectComm.Deterministic.Binary.Signed
public import Lemmata.PerfectComm.Deterministic.Time.Width

@[expose] public section

/-! Exact normalized rational arithmetic, floor to a natural number,
and cross multiplication for order. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

open StabGen.Time (Tape Bits Fits)
variable {r z : I → ℚ} {A B : I → Tape} {P Q : I → List Tape}

instance : Wire ℚ where
  pack x := pack (x.num,x.den)
  inj := by
    intro x y h
    obtain ⟨p,q⟩ := Prod.mk.inj (Wire.inj h)
    exact Rat.ext p q

theorem pack_rat (x : ℚ) : pack x = pack (x.num,x.den) := rfl

namespace Can

theorem fraction (h : Can s r) : Can s (fun i => ((r i).num,(r i).den)) :=
  h.cast (fun _ => rfl)

theorem num (h : Can s r) : Can s (fun i => (r i).num) := h.fraction.fst

theorem den (h : Can s r) : Can s (fun i => (r i).den) := h.fraction.snd

theorem rat {x : I → ℤ} (h : Can s x) (k : Can s a)
    (eq : ∀ i, x i = (r i).num) (den : ∀ i, a i = (r i).den) : Can s r :=
  (h.pair k).cast (fun _ => by rw [eq,den]; rfl)

theorem reduce {x : I → ℤ} (h : Can s x) (k : Can s a)
    (num : ∀ i, (r i).num = x i / ((x i).natAbs.gcd (a i) : ℕ))
    (den : ∀ i, (r i).den = a i / (x i).natAbs.gcd (a i)) : Can s r := by
  have g := h.abs.gcd k
  exact (h.exactDiv g (fun _ => Nat.gcd_dvd_left ..)).rat (k.div g)
    (fun _ => (num _).symm) (fun _ => (den _).symm)

theorem natRat (h : Can s a) : Can s (fun i => (a i : ℚ)) :=
  h.ofNat.rat (fixed _ 1) (fun _ => (Rat.num_natCast _).symm) (fun _ => (Rat.den_natCast _).symm)

theorem qadd (h : Can s r) (k : Can s z) : Can s (fun i => r i + z i) :=
  ((h.num.imul k.den.ofNat).iadd (k.num.imul h.den.ofNat)).reduce
    (h.den.mul k.den) (fun _ => Rat.num_add ..) (fun _ => Rat.den_add ..)

theorem qmul (h : Can s r) (k : Can s z) : Can s (fun i => r i * z i) :=
  (h.num.imul k.num).reduce (h.den.mul k.den) (fun _ => Rat.num_mul ..) (fun _ => Rat.den_mul ..)

theorem qneg (h : Can s r) : Can s (fun i => -r i) :=
  h.num.neg.rat h.den (fun _ => by simp) (fun _ => by simp)

theorem qinv (h : Can s r) : Can s (fun i => (r i)⁻¹) :=
  (h.num.sign.imul h.den.ofNat).rat (h.num.abs.natZero.ite (fixed _ 1) h.num.abs)
    (fun _ => (Rat.num_inv _).symm) (fun _ => by simp [Rat.den_inv])

theorem qfloor (h : Can s r) : Can s (fun i => ⌊r i⌋₊) :=
  (h.num.parts.fst.div h.den).congr (fun _ => by
    rw [← Int.floor_toNat,Rat.floor_def',ediv_posPart])

theorem qle (h : Can s r) (k : Can s z) : Test s (fun i => r i ≤ z i) :=
  ((h.num.imul k.den.ofNat).ile (k.num.imul h.den.ofNat)).congr (fun _ => (Rat.le_iff ..).symm)

theorem qlt (h : Can s r) (k : Can s z) : Test s (fun i => r i < z i) :=
  (k.qle h).not.congr (fun _ => not_le)

theorem qeq (h : Can s r) (k : Can s z) : Test s (fun i => r i = z i) :=
  ((h.qle k).and (k.qle h)).congr (fun _ => le_antisymm_iff.symm)

end Can
end Lemmata.PerfectComm.StabGen.Binary
