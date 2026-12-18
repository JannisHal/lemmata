module

public import Lemmata.PerfectComm.Deterministic.Binary.Divide

@[expose] public section

/-! Signed integers as positive and negative parts. The exact divisions
used in rational normalization are implemented by binary long division. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

instance : Wire ℤ where
  pack x := pack (x.toNat,(-x).toNat)
  inj := by
    intro x y h
    obtain ⟨p,q⟩ := Prod.mk.inj (Wire.inj h)
    omega

theorem pack_int (x : ℤ) : pack x = pack (x.toNat,(-x).toNat) := rfl

theorem int_repr (x : ℤ) : (x.toNat : ℤ) - (-x).toNat = x := by omega

theorem ediv_posPart (x : ℤ) (n : ℕ) : (x / (n:ℤ)).toNat = x.toNat / n := by
  by_cases z : n = 0
  · simp [z]
  by_cases l : 0 ≤ x
  · have eq := Int.natCast_ediv x.toNat n
    rw [Int.toNat_of_nonneg l] at eq
    rw [← eq,Int.toNat_natCast]
  · have neg : x / (n:ℤ) < 0 := Int.ediv_lt_of_lt_mul (by omega) (by simpa using not_le.mp l)
    rw [Int.toNat_of_nonpos neg.le,Int.toNat_of_nonpos (not_le.mp l).le,Nat.zero_div]

namespace Can
variable {x y : I → ℤ}

theorem parts (h : Can s x) : Can s (fun i => ((x i).toNat,(-(x i)).toNat)) :=
  h.cast (fun _ => rfl)

theorem integer (h : Can s a) (k : Can s b) :
    Can s (fun i => (a i:ℤ) - b i) := by
  apply (h.subs k).cast
  intro i
  rw [pack_int]
  exact congrArg pack (Prod.ext (by dsimp; omega) (by dsimp; omega))

theorem ofNat (h : Can s a) : Can s (fun i => (a i : ℤ)) :=
  (h.integer (fixed _ 0)).congr (fun _ => by simp)

theorem neg (h : Can s x) : Can s (fun i => -x i) :=
  (h.parts.snd.integer h.parts.fst).congr (fun _ => by omega)

theorem abs (h : Can s x) : Can s (fun i => (x i).natAbs) :=
  (h.parts.fst.add h.parts.snd).congr (fun _ => by omega)

theorem iadd (h : Can s x) (k : Can s y) : Can s (fun i => x i + y i) :=
  ((h.parts.fst.add k.parts.fst).integer (h.parts.snd.add k.parts.snd)).congr (fun _ => by omega)

theorem imul (h : Can s x) (k : Can s y) : Can s (fun i => x i * y i) := by
  have P := (h.parts.fst.mul k.parts.fst).add (h.parts.snd.mul k.parts.snd)
  have N := (h.parts.fst.mul k.parts.snd).add (h.parts.snd.mul k.parts.fst)
  apply (P.integer N).congr
  intro i
  conv_rhs => rw [← int_repr (x i),← int_repr (y i)]
  push_cast
  ring

theorem ile (h : Can s x) (k : Can s y) : Test s (fun i => x i ≤ y i) :=
  ((h.parts.fst.add k.parts.snd).le (k.parts.fst.add h.parts.snd)).congr (fun _ => by omega)

theorem sign (h : Can s x) : Can s (fun i => (x i).sign) := by
  apply ((h.ile (fixed _ 0)).ite
    ((h.abs.natZero).ite (fixed _ 0) (fixed _ (-1))) (fixed _ 1)).congr
  intro i
  rcases lt_trichotomy (x i) 0 with l|l|l
  · rw [ite_eq_left l.le,ite_eq_right (by omega),Int.sign_eq_neg_one_of_neg l]
  · simp [l]
  · rw [ite_eq_right (not_le.mpr l),Int.sign_eq_one_of_pos l]

theorem exactDiv (h : Can s x) (k : Can s a) (dvd : ∀ i, a i ∣ (x i).natAbs) :
    Can s (fun i => x i/(a i:ℤ)) := by
  apply ((h.parts.fst.div k).pair (h.parts.snd.div k)).cast
  intro i
  rw [pack_int (x i / _),← Int.neg_ediv_of_dvd (Int.natCast_dvd.mpr (dvd i)),
    ediv_posPart,ediv_posPart]

end Can
end Lemmata.PerfectComm.StabGen.Binary
