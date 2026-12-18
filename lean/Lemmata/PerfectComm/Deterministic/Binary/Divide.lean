module

public import Lemmata.PerfectComm.Deterministic.Binary.Add

@[expose] public section

/-! Long division and Euclid's algorithm. Two Euclidean steps
at least halve the second operand. A fold over its bits suffices. -/

namespace Lemmata.PerfectComm.StabGen.Binary
open StabGen.Time (Small World budget)

variable {I J K : Type} {s : Scope I} {t : Scope J} {w : Scope K} {f : J → I} {g : K → J}
  {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {x y : I → α} {u : I → β} {v : I → γ}
  {L M : I → List α} {a b d : I → ℕ} {p q : I → Bool}

def divStep (m : ℕ) (u : Bool) (x : ℕ × ℕ) : ℕ × ℕ :=
  let v := Nat.bit u x.2
  if m = 0 then (0,v)
  else if m ≤ v then (Nat.bit true x.1,v-m)
  else (Nat.bit false x.1,v)

theorem divStep_ok (m n : ℕ) (u : Bool) :
    divStep m u (n/m,n%m) = (Nat.bit u n / m,Nat.bit u n % m) := by
  by_cases z : m = 0
  · simp [divStep,z]
  have pos : 0 < m := Nat.pos_of_ne_zero z
  have sm : Nat.bit u (n%m) < 2*m := by
    have := Nat.mod_lt n pos
    rw [Nat.bit_val]
    cases u <;> simp <;> omega
  have eq : Nat.bit u (n%m) + m * (2 * (n/m)) = Nat.bit u n := by
    rw [Nat.bit_val,Nat.bit_val]
    linarith only [Nat.mod_add_div n m]
  simp only [divStep,ite_eq_right z]
  split
  next h =>
    symm
    rw [Prod.mk.injEq,Nat.div_mod_unique pos, Nat.bit_val true]
    simp only [Bool.toNat_true,Nat.mul_add,Nat.mul_one]
    omega
  next h =>
    symm
    rw [Prod.mk.injEq,Nat.div_mod_unique pos, Nat.bit_val false]
    simp only [Bool.toNat_false,Nat.add_zero]
    exact ⟨eq,lt_of_not_ge h⟩

namespace Can

theorem divMod (h : Can s a) (k : Can s b) : Can s (fun i => (a i/b i,a i%b i)) := by
  apply h.byBits (fun i n => (n/b i,n%b i)) ((fixed _ (0,0)).congr (fun _ => by simp))
    ((h.natBound.add h.natBound).add (Small.const _ 1))
  · intro i n l
    rw [size_pair]
    exact Nat.add_le_add_right (Nat.add_le_add (len_mono ((Nat.div_le_self ..).trans l))
      (len_mono ((Nat.mod_le ..).trans l))) _
  · intro J t f r x u _ hu prev
    have v := prev.snd.bit hu
    have m := k.pull r
    have y := (prev.fst.bit (fixed _ true)).pair (v.sub m)
    have z := (prev.fst.bit (fixed _ false)).pair v
    exact (m.natZero.ite ((fixed _ 0).pair v) ((m.le v).ite y z)).congr
      (fun j => divStep_ok (b (f j)) (x j) (u j))

theorem div (h : Can s a) (k : Can s b) : Can s (fun i => a i/b i) := (h.divMod k).fst

theorem mod (h : Can s a) (k : Can s b) : Can s (fun i => a i%b i) := (h.divMod k).snd

end Can

def euclid (v : ℕ × ℕ) : ℕ × ℕ :=
  if v.2 = 0 then v else (v.2,v.1%v.2)

theorem euclid_inv (v : ℕ × ℕ) :
    Nat.gcd (euclid v).1 (euclid v).2 = Nat.gcd v.1 v.2 := by
  unfold euclid
  split
  · rfl
  · simp only
    rw [Nat.gcd_comm v.1,Nat.gcd_rec v.2 v.1,Nat.gcd_comm]

theorem euclid_max (v : ℕ × ℕ) :
    max (euclid v).1 (euclid v).2 ≤ max v.1 v.2 := by
  unfold euclid
  split
  · exact le_rfl
  · exact max_le (le_max_right ..) ((Nat.mod_le ..).trans (le_max_left ..))

theorem euclid_half (v : ℕ × ℕ) : (euclid (euclid v)).2 ≤ v.2 / 2 := by
  rcases v with ⟨x,y⟩
  by_cases z : y = 0
  · simp [euclid,z]
  have lt := Nat.mod_lt x (Nat.pos_of_ne_zero z)
  by_cases r : x%y = 0
  · simp [euclid,z,r]
  simp only [euclid,ite_eq_right z,ite_eq_right r]
  by_cases low : x%y ≤ y/2
  · exact (Nat.mod_lt _ (Nat.pos_of_ne_zero r)).le.trans low
  · rw [Nat.mod_eq_sub_mod lt.le]
    exact (Nat.mod_le ..).trans (by omega)

def round (v : ℕ × ℕ) := euclid (euclid v)

theorem rounds (v : ℕ × ℕ) (k : ℕ) :
    let r := round^[k] v
    Nat.gcd r.1 r.2 = Nat.gcd v.1 v.2 ∧ max r.1 r.2 ≤ max v.1 v.2 ∧ r.2 ≤ part v.2 k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨(euclid_inv _).trans ((euclid_inv _).trans ih.1),
      (euclid_max _).trans ((euclid_max _).trans ih.2.1),
      (euclid_half _).trans (by rw [part_succ,Nat.div2_val]; exact Nat.div_le_div_right ih.2.2)⟩

theorem gcd_out (x y : ℕ) :
    (round^[y.bits.length] (x,y)).1 = x.gcd y := by
  obtain ⟨g,_,sm⟩ := rounds (x,y) y.bits.length
  have eq : part y y.bits.length = 0 := part_over (Nat.size_eq_bits_len y).symm.le
  have z : (round^[y.bits.length] (x,y)).2 = 0 := Nat.eq_zero_of_le_zero (sm.trans eq.le)
  rw [z,Nat.gcd_zero_right] at g
  exact g

theorem Can.euclidean {z : I → ℕ × ℕ} (h : Can s z) :
    Can s (fun i => euclid (z i)) :=
  h.snd.natZero.ite h (h.snd.pair (h.fst.mod h.snd))

theorem Can.gcd (h : Can s a) (k : Can s b) : Can s (fun i => (a i).gcd (b i)) := by
  have w := (Small.const _ 1).add ((h.digits.add k.digits).mul (Small.const _ 4))
  suffices hh : Can s (fun i => round^[(b i).bits.length] (a i,b i)) by
    exact hh.fst.congr (fun _ => gcd_out ..)
  apply k.binary.iterate (h.pair k) (fun _ => round) ((w.add w).add (Small.const _ 1))
  · intro i j _
    have le := (rounds (a i,b i) j).2.1
    have low (v : ℕ) (e : v ≤ max (a i) (b i)) : size v ≤ 1 + ((a i).size+(b i).size)*4 := by
      rcases le_max_iff.mp e with l|l
      · have := len_mono l; omega
      · have := len_mono l; omega
    change size (round^[j] (a i,b i)).1 + size (round^[j] (a i,b i)).2 + 1 ≤ _
    exact Nat.add_le_add_right (Nat.add_le_add (low _ ((le_max_left ..).trans le))
      (low _ ((le_max_right ..).trans le))) _
  · intro J t f r l le prev
    exact prev.euclidean.euclidean

end Lemmata.PerfectComm.StabGen.Binary
