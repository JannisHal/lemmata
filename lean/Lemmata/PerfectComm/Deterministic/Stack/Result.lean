module

public import Lemmata.PerfectComm.Deterministic.Stack.Simulate

@[expose] public section

/-! Composition of both compilers. The time bound counts ordinary
Turing transitions and also bounds the length of the printed word. -/

namespace Lemmata.PerfectComm.StabGen.Turing
open StabGen.Binary (BitProg Cell)
open StabGen.Stack (compile lower factor Key)

def machine (p : BitProg) : Machine (Key (compile p) ⊕ Key (compile p)) :=
  simulate (lower (compile p))

theorem compile_ok (p : BitProg) (x : Cell) :
    ∃ k ≤ 2 * factor p * (p.execute x).2,
      (machine p).run x.bits k = (none,load (p.execute x).1.bits) := by
  obtain ⟨k,bound,h⟩ := Stack.execute_ok p x
  exact ⟨2*k,by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ bound,simulate_ok _ _ _ _ h⟩

theorem bounded (p : BitProg) (x y : Cell) {B C : ℕ} (pos : 0 < B)
    (out : (p.execute x).1 = y) (time : (p.execute x).2 ≤ 2^(C*B)) :
    let limit := 2^((2 * factor p + C)*B)
    (∃ k ≤ limit, (machine p).run x.bits k = (none,load y.bits)) ∧
    x.bits.length + y.bits.length ≤ limit := by
  let K := 2 * factor p
  have two : K ≤ 2^(K*B) := Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ pos))
  obtain ⟨k,bound,h⟩ := compile_ok p x
  rw [out] at h
  refine ⟨⟨k,bound.trans ?_,h⟩,?_⟩
  · rw [Nat.add_mul,pow_add]
    exact Nat.mul_le_mul two time
  · rw [Cell.length_bits,Cell.length_bits,← out]
    apply le_trans (Nat.le_succ _)
    apply le_trans (p.charged x)
    exact time.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_right _ (Nat.le_add_left ..)))

theorem load_injective : Function.Injective load := by
  intro u v h
  apply List.ext_getElem?
  intro i
  have read := congrFun (congrFun h (.port .data)) (i : ℤ)
  simpa [load,contents,show ¬ (i : ℤ) < 0 by omega] using read

end Lemmata.PerfectComm.StabGen.Turing
